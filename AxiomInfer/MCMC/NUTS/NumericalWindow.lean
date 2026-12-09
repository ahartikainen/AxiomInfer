import AxiomInfer.MCMC.NUTS.HamiltonianWindow
import AxiomInfer.MCMC.NUTS.CertifiedStopping
import AxiomInfer.MCMC.HMC.IntervalTransition
import AxiomInfer.Probability.RealCategorical
import AxiomInfer.Numerics.ExpBox

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace AxiomInfer.NUTS

open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory
open scoped BigOperators ENNReal

/-- Ordered real weights on a stopped dyadic block, extended by zeros.
The categorical kernel's finite sums and numerical prefixes use identical indices. -/
noncomputable def stoppedRealWeights (test : Nat → Nat → Bool) (D i : Nat) (w : Nat → ℝ) : Nat → ℝ :=
  fun j => if j < 2^D ∧ sameStopped test D i j then w j else 0

theorem stopped_real_weights_nonneg (test : Nat → Nat → Bool) (D i : Nat) (w : Nat → ℝ)
    (hw : ∀ j, 0 ≤ w j) (j : Nat) : 0 ≤ stoppedRealWeights test D i w j := by
  unfold stoppedRealWeights
  split <;> simp [hw]

/-- Actual fallible stopped-block selection for arbitrary real weights.
No quantization of Boltzmann masses. A failure to enclose a weight or
certify the uniform comparison returns none rather than a root sample. -/
def boxStoppedRealSelect (p D i : Nat) (check : Nat → Nat → Option Bool)
    (w : Nat → Option RatInterval) (u : RatInterval) : Option Nat := do
  let depth ← checkedGrow check i D
  let weights := fun j : Nat => if j < 2^D ∧ ancestor depth i = ancestor depth j then w j else some (RatInterval.point 0)
  if ∀ j : Fin (2^D), (weights j.val).isSome then
    boxRealSelect p (fun j => (weights j).getD (RatInterval.point 0)) (2^D) u
  else none

theorem box_stopped_real_select_sound (p D i : Nat) (check : Nat → Nat → Option Bool) (test : Nat → Nat → Bool)
    (ht : TestRefines check test) (b : Nat → Option RatInterval) (w : Nat → ℝ)
    (hb : ∀ j a, b j = some a → Contains a.real (w j)) (hw : ∀ j, 0 ≤ w j)
    (u : RatInterval) (ur : ℝ) (hu : Contains u.real ur) (j : Nat)
    (h : boxStoppedRealSelect p D i check b u = some j) :
    let v := stoppedRealWeights test D i w
    realSelect v (2^D) (ur*realPrefix v (2^D)) = some j := by
  unfold boxStoppedRealSelect at h
  cases hd : checkedGrow check i D with
  | none => simp [hd] at h
  | some depth =>
    have he := checked_grow_sound check test ht i D depth hd
    simp only [hd] at h
    dsimp at h
    split at h
    next hs =>
      apply box_real_select_sound p _ _ _ (stopped_real_weights_nonneg test D i w hw) _ u ur hu j h
      intro k
      by_cases hk : k < 2^D
      · by_cases ha : ancestor depth i = ancestor depth k
        · have hs' : (b k).isSome := by simpa [hk,ha] using hs ⟨k,hk⟩
          cases hk' : b k with
          | none => simp [hk'] at hs'
          | some a => simpa [hk,ha,hk',stoppedRealWeights,sameStopped,he] using hb k a hk'
        · simpa [hk,ha,stoppedRealWeights,sameStopped,he] using rat_point_sound 0
      · simpa [hk,stoppedRealWeights] using rat_point_sound 0
    next => contradiction

/-- Boltzmann weight computed from an interval energy, including the
arbitrary positive scale. The exact law is invariant to the common scale. -/
def boxBoltzmann (terms parts : Nat) (c : ℚ) (e : RatInterval) : Option RatInterval :=
  (expBox e.neg terms parts).map (fun r => nonnegativeBox ((RatInterval.point c).mul r))

theorem box_boltzmann_sound (terms parts : Nat) (c : ℚ) (hc : 0 ≤ c) (e b : RatInterval) (E : ℝ)
    (he : Contains e.real E) (hb : boxBoltzmann terms parts c e = some b) : Contains b.real ((c : ℝ)*Real.exp (-E)) := by
  unfold boxBoltzmann at hb
  cases hx : expBox e.neg terms parts with
  | none => simp [hx] at hb
  | some r =>
    simp [hx] at hb
    rw [← hb]
    exact nonnegative_box_sound _ _ (rat_mul_sound _ _ _ _ (rat_point_sound c)
      (exp_box_sound _ _ _ _ _ (rat_neg_sound _ _ he) hx)) (mul_nonneg (by exact_mod_cast hc) (Real.exp_pos _).le)

/-- Certified momentum sum and generalized U-turn tests on the same
ordered trajectory as the exact continuous kernel. -/
def boxNodeMomentum {d : Nat} (p : Nat) (leaf : Nat → Phase (BoxVec d)) (depth block : Nat) : BoxVec d :=
  fun i => boxPrefix p (fun j => (leaf (block*2^depth+j)).2 i) (2^depth)

theorem box_node_momentum_sound {d : Nat} (p : Nat) (leaf : Nat → Phase (BoxVec d))
    (step : Phase (Vec d) ≃ᵐ Phase (Vec d)) (a : Phase (Vec d))
    (hl : ∀ j, phaseContains (leaf j) (shiftPower step j a)) (depth block : Nat) :
    boxContains (boxNodeMomentum p leaf depth block) (nodeMomentum step a depth block) := by
  intro i
  exact box_prefix_sound p _ _ (fun j => (hl (block*2^depth+j)).2 i) _

def boxNodeTest {d : Nat} (p : Nat) (leaf : Nat → Phase (BoxVec d)) (V : BoxVec d → BoxVec d)
    (depth block : Nat) : Option Bool :=
  let rho := boxNodeMomentum p leaf depth block
  checkedNode (vectorDot p (V (leaf (block*2^depth)).2) rho)
    (vectorDot p (V (leaf (block*2^depth+2^depth-1)).2) rho)

theorem box_node_test_refines {d : Nat} (p : Nat) (leaf : Nat → Phase (BoxVec d))
    (step : Phase (Vec d) ≃ᵐ Phase (Vec d)) (a : Phase (Vec d))
    (hl : ∀ j, phaseContains (leaf j) (shiftPower step j a)) (v : Vec d → Vec d) (V : BoxVec d → BoxVec d)
    (hv : BoxOracle v V) : TestRefines (boxNodeTest p leaf V) (nodeTest step v a) := by
  intro depth block b h
  have hr := box_node_momentum_sound p leaf step a hl depth block
  have hL := vector_dot_sound p _ _ _ _ (hv _ _ (hl (block*2^depth)).2) hr
  have hR := vector_dot_sound p _ _ _ _ (hv _ _ (hl (block*2^depth+2^depth-1)).2) hr
  exact (checked_node_sound _ _ _ _ hL hR b h).symm

/-- The window anchor can be constructed by reverse leapfrog; all leaves
then use the forward step. The reference intentionally recomputes leaves;
an incremental tree/cache implementation needs a separate refinement. -/
def boxWindow {d : Nat} (p offset : Nat) (G V : BoxVec d → BoxVec d) (z : Phase (BoxVec d)) : Nat → Phase (BoxVec d) :=
  let a := boxIntegrate p (fun x i => (G x i).neg) (fun x i => (V x i).neg) offset z
  fun j => boxIntegrate p G V j a

theorem shift_power_apply_integrate {d : Nat} (g v : Vec d → Vec d) (hg : Measurable g) (hv : Measurable v)
    (n : Nat) (z : Phase (Vec d)) : shiftPower (leapfrogEquiv g v hg hv) n z = integrate g v n z := by
  induction n with
  | zero => rfl
  | succ n ih => change leapfrog g v (shiftPower (leapfrogEquiv g v hg hv) n z) = _; rw [ih]; rfl

theorem shift_power_inverse_integrate {d : Nat} (g v : Vec d → Vec d) (hg : Measurable g) (hv : Measurable v)
    (n : Nat) (z : Phase (Vec d)) : (shiftPower (leapfrogEquiv g v hg hv) n).symm z =
      integrate (fun q => -g q) (fun q => -v q) n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change (shiftPower (leapfrogEquiv g v hg hv) n).symm (leapfrog (fun q => -g q) (fun q => -v q) z) = _
    rw [ih]
    clear ih
    induction n with
    | zero => rfl
    | succ n ih' => simp only [integrate] at *; rw [ih']

theorem box_window_sound {d : Nat} (p offset : Nat) (g v : Vec d → Vec d) (hg : Measurable g) (hv : Measurable v)
    (G V : BoxVec d → BoxVec d) (hG : BoxOracle g G) (hV : BoxOracle v V)
    (z : Phase (BoxVec d)) (r : Phase (Vec d)) (hz : phaseContains z r) (j : Nat) :
    phaseContains (boxWindow p offset G V z j)
      (shiftPower (leapfrogEquiv g v hg hv) j ((shiftPower (leapfrogEquiv g v hg hv) offset).symm r)) := by
  rw [shift_power_inverse_integrate, shift_power_apply_integrate]
  apply box_integrate_sound p g v G V hG hV j
  apply box_integrate_sound p (fun q => -g q) (fun q => -v q) _ _ _ _ offset z r hz
  · intro a x ha i
    exact rat_neg_sound _ _ (hG a x ha i)
  · intro a x ha i
    exact rat_neg_sound _ _ (hV a x ha i)

/-- Full numerical reference step: backward anchor, forward leaves, recursive
U-turn stopping, Boltzmann weights, continuous uniform, and selected phase
state. All attempts use the original offset and uniform. -/
def boxNutsStep {d : Nat} (p D offset terms parts : Nat) (c : ℚ)
    (G Drift Velocity : BoxVec d → BoxVec d) (H : Phase (BoxVec d) → RatInterval)
    (z : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) := do
  if offset ≥ 2^D then none else
    let leaf := boxWindow p offset G Drift z
    let j ← boxStoppedRealSelect p D offset (boxNodeTest p leaf Velocity) (fun k => boxBoltzmann terms parts c (H (leaf k))) u
    return leaf j

theorem box_nuts_step_sound {d : Nat} (p D offset terms parts : Nat) (c : ℚ) (hc : 0 < c)
    (g v vel : Vec d → Vec d) (hg : Measurable g) (hv : Measurable v)
    (G V W : BoxVec d → BoxVec d) (hG : BoxOracle g G) (hV : BoxOracle v V) (hW : BoxOracle vel W)
    (E : Phase (Vec d) → ℝ) (H : Phase (BoxVec d) → RatInterval) (hH : EnergyOracle E H)
    (z out : Phase (BoxVec d)) (r : Phase (Vec d)) (hz : phaseContains z r) (u : RatInterval) (ur : ℝ)
    (hu : Contains u.real ur) (h : boxNutsStep p D offset terms parts c G V W H z u = some out) :
    let step := leapfrogEquiv g v hg hv
    let a := (shiftPower step offset).symm r
    let w := stoppedRealWeights (nodeTest step vel a) D offset (fun k => (c : ℝ)*Real.exp (-E (shiftPower step k a)))
    ∃ j, offset < 2^D ∧ realSelect w (2^D) (ur*realPrefix w (2^D)) = some j ∧
      phaseContains out (shiftPower step j a) := by
  let step := leapfrogEquiv g v hg hv
  let a := (shiftPower step offset).symm r
  let leaf := boxWindow p offset G V z
  let w := fun k => (c : ℝ)*Real.exp (-E (shiftPower step k a))
  have hl : ∀ j, phaseContains (leaf j) (shiftPower step j a) := box_window_sound p offset g v hg hv G V hG hV z r hz
  have ht := box_node_test_refines p leaf step a hl vel W hW
  have hb (j : Nat) (b : RatInterval) (hb : boxBoltzmann terms parts c (H (leaf j)) = some b) : Contains b.real (w j) :=
    box_boltzmann_sound terms parts c hc.le _ _ _ (hH _ _ (hl j)) hb
  unfold boxNutsStep at h
  split at h
  next => contradiction
  next ho =>
    change (do let j ← boxStoppedRealSelect p D offset (boxNodeTest p leaf W) (fun k => boxBoltzmann terms parts c (H (leaf k))) u; pure (leaf j)) = some out at h
    cases hs : boxStoppedRealSelect p D offset (boxNodeTest p leaf W) (fun k => boxBoltzmann terms parts c (H (leaf k))) u with
    | none => simp [hs] at h
    | some j =>
      simp [hs] at h
      rw [← h]
      exact ⟨j,lt_of_not_ge ho,box_stopped_real_select_sound p D offset _ _ ht _ w hb
        (fun _ => mul_nonneg (by exact_mod_cast hc.le) (Real.exp_pos _).le) u ur hu j hs,hl j⟩

/-- Identification of the numerical selector's ideal cells with the exact
weighted phase kernel, for the same window and root. -/
theorem stopped_real_weight_total {d : Nat} (step : Phase (Vec d) ≃ᵐ Phase (Vec d))
    (vel : Vec d → Vec d) (hv : Measurable vel) (D : Nat) (w : Phase (Vec d) → ℝ)
    (a : Phase (Vec d)) (i : Fin (2^D)) :
    realPrefix (stoppedRealWeights (nodeTest step vel a) D i.val (fun k => w (shiftPower step k a))) (2^D) =
      windowTotal (hamiltonianWindow step vel hv D) w a i := by
  unfold realPrefix windowTotal
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [stoppedRealWeights,windowWeight,hamiltonianWindow,j.isLt] <;> rfl

theorem stopped_real_selection_mass {d : Nat} (step : Phase (Vec d) ≃ᵐ Phase (Vec d))
    (vel : Vec d → Vec d) (hv : Measurable vel) (D : Nat) (w : Phase (Vec d) → ℝ)
    (hw : ∀ z, 0 < w z) (a : Phase (Vec d)) (i j : Fin (2^D)) :
    let b := stoppedRealWeights (nodeTest step vel a) D i.val (fun k => w (shiftPower step k a))
    (volume : Measure ℝ) {u | 0 ≤ u ∧ u < 1 ∧ realSelect b (2^D) (u*realPrefix b (2^D)) = some j.val} =
      ENNReal.ofReal (windowMass (hamiltonianWindow step vel hv D) w a i j) := by
  dsimp only
  rw [real_select_uniform_mass _ (stopped_real_weights_nonneg _ _ _ _ (fun k => (hw _).le)) _ _
    (by rw [stopped_real_weight_total step vel hv D w a i]; exact window_total_positive _ w hw a i) j.isLt]
  rw [stopped_real_weight_total step vel hv D w a i]
  simp [windowMass,windowWeight,hamiltonianWindow,stoppedRealWeights,j.isLt] <;> rfl

end AxiomInfer.NUTS

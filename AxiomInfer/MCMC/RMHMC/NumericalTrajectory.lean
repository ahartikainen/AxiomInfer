import AxiomInfer.MCMC.RMHMC.GeneralizedLeapfrog
import AxiomInfer.MCMC.RMHMC.VectorResidual
import AxiomInfer.MCMC.HMC.IntervalTransition

set_option autoImplicit false
namespace AxiomInfer.RMHMC

open AxiomInfer.HMC AxiomInfer.Numerics
open scoped NNReal

/-- Local, rather than global, contraction. A nonlinear RMHMC force can be
 quadratic in momentum and fail to be globally Lipschitz. A valid local
 certificate requires a complete forward-invariant set and a contraction
 of its restriction. Uniqueness is only within that set. -/
theorem local_root_exists_unique {d : Nat} (F : Vec d → Vec d) (s : Set (Vec d))
    (hs : IsClosed s) (hm : Set.MapsTo F s s) (k : ℝ≥0)
    (hc : ContractingWith k (hm.restrict F s s)) (x : Vec d) (hx : x ∈ s) :
    ∃! y : s, F y.val = y.val := by
  letI : CompleteSpace s := hs.isComplete.completeSpace_coe
  letI : Nonempty s := ⟨⟨x,hx⟩⟩
  refine ⟨ContractingWith.fixedPoint _ hc, ?_, ?_⟩
  · exact congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hc)
  · intro y hy
    exact ContractingWith.fixedPoint_unique hc (Subtype.ext hy)

theorem local_root_residual_bound {d : Nat} (F : Vec d → Vec d) (s : Set (Vec d))
    (hm : Set.MapsTo F s s) (k : ℝ≥0) (hc : ContractingWith k (hm.restrict F s s))
    (x y : Vec d) (hx : x ∈ s) (hy : y ∈ s) (hf : F y = y) :
    dist x y ≤ dist x (F x) / (1-(k : ℝ)) := by
  exact ContractingWith.dist_le_of_fixedPoint hc (⟨x,hx⟩ : s) (y := ⟨y,hy⟩) (Subtype.ext hf)

/-- Same executable residual box as the global certificate, but the error
 theorem only needs the locally certified root and approximate iterate to
 lie in the same forward-invariant contraction domain. -/
theorem local_vector_root_box_sound {d : Nat} (F : Vec d → Vec d) (s : Set (Vec d))
    (hm : Set.MapsTo F s s) (k : ℝ≥0) (hc : ContractingWith k (hm.restrict F s s))
    (x : Fin d → ℚ) (y : Vec d) (hx : (fun i => (x i : ℝ)) ∈ s) (hy : y ∈ s) (hf : F y = y)
    (c : ℚ) (fx out : Fin d → RatInterval) (hk : (k : ℝ) = (c : ℝ))
    (hfx : ∀ i, Contains (fx i).real (F (fun j => (x j : ℝ)) i))
    (ho : vectorRootBox x c fx = some out) : boxContains out y := by
  unfold vectorRootBox at ho
  split at ho
  next h =>
    rw [← Option.some.inj ho]
    have hp : (0 : ℝ) < 1-(c : ℝ) := sub_pos.mpr (by exact_mod_cast h.2)
    have hb := local_root_residual_bound F s hm k hc _ y hx hy hf
    rw [hk] at hb
    have hh := le_trans hb (div_le_div_of_nonneg_right (vector_residual_sound x fx _ hfx) hp.le)
    have hr : (0 : ℝ) ≤ (vectorResidual x fx : ℝ)/(1-(c : ℝ)) :=
      div_nonneg (by exact_mod_cast vector_residual_nonneg x fx) hp.le
    intro i
    have hcoord := (dist_pi_le_iff hr).mp hh i
    rw [Real.dist_eq] at hcoord
    change (↑(x i-vectorResidual x fx/(1-c)) : ℝ) ≤ y i ∧ y i ≤ (↑(x i+vectorResidual x fx/(1-c)) : ℝ)
    push_cast
    obtain ⟨hl,hu⟩ := abs_le.mp hcoord
    constructor <;> linarith
  next => contradiction

/-- All three operations may explicitly fail. Kick/drift must enclose the
 exact chosen root for EVERY input represented by the two input boxes;
 the local residual theorem alone only covers an exact input/root pair. -/
structure BoxImplicitOps (d : Nat) where
  kick : BoxVec d → BoxVec d → Option (BoxVec d)
  drift : BoxVec d → BoxVec d → Option (BoxVec d)
  force : BoxVec d → BoxVec d → Option (BoxVec d)

def RootOracle {d : Nat} (f : Vec d → Vec d → Vec d) (F : BoxVec d → BoxVec d → Option (BoxVec d)) : Prop :=
  ∀ a b x y out, boxContains a x → boxContains b y → F a b = some out → boxContains out (f x y)

def BoxImplicitRefines {d : Nat} (o : ImplicitOps d) (eps : ℝ) (b : BoxImplicitOps d) : Prop :=
  RootOracle (o.kickRoot eps) b.kick ∧ RootOracle (o.driftRoot eps) b.drift ∧ RootOracle o.force b.force

/-- The executable generalized leapfrog follows the actual two implicit
 solves and explicit final kick. None is unresolved, never rejection. -/
def boxGeneralizedStep {d : Nat} (p : Nat) (eps : ℚ) (o : BoxImplicitOps d)
    (z : Phase (BoxVec d)) : Option (Phase (BoxVec d)) := do
  let r ← o.kick z.1 z.2
  let q ← o.drift z.1 r
  let f ← o.force q r
  return (q,boxAdd p r (boxScale (fun _ => -(eps/2)) f))

theorem box_generalized_step_sound {d : Nat} (p : Nat) (eps : ℚ) (o : ImplicitOps d) (b : BoxImplicitOps d)
    (h : BoxImplicitRefines o (eps : ℝ) b) (a out : Phase (BoxVec d)) (z : Phase (Vec d))
    (ha : phaseContains a z) (ho : boxGeneralizedStep p eps b a = some out) :
    phaseContains out (generalizedStep o (eps : ℝ) z) := by
  unfold boxGeneralizedStep at ho
  cases hr : b.kick a.1 a.2 with
  | none => simp [hr] at ho
  | some r =>
    have hR := h.1 _ _ _ _ _ ha.1 ha.2 hr
    cases hq : b.drift a.1 r with
    | none => simp [hr,hq] at ho
    | some q =>
      have hQ := h.2.1 _ _ _ _ _ ha.1 hR hq
      cases hf : b.force q r with
      | none => simp [hr,hq,hf] at ho
      | some f =>
        have hF := h.2.2 _ _ _ _ _ hQ hR hf
        simp [hr,hq,hf] at ho
        rw [← ho]
        refine ⟨hQ,?_⟩
        have hs := box_scale_sound (fun _ : Fin d => -(eps/2)) f _ hF
        have hadd := box_add_sound p _ _ _ _ hR hs
        intro i
        convert hadd i using 1
        simp only [generalizedStep,Pi.add_apply, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]
        ring

def boxGeneralizedRun {d : Nat} (p : Nat) (eps : ℚ) (o : BoxImplicitOps d) : Nat → Phase (BoxVec d) → Option (Phase (BoxVec d))
  | 0,z => some z
  | n+1,z => do
    let a ← boxGeneralizedRun p eps o n z
    boxGeneralizedStep p eps o a

noncomputable def generalizedRun {d : Nat} (eps : ℝ) (o : ImplicitOps d) : Nat → Phase (Vec d) → Phase (Vec d)
  | 0,z => z
  | n+1,z => generalizedStep o eps (generalizedRun eps o n z)

theorem box_generalized_run_sound {d : Nat} (p n : Nat) (eps : ℚ) (o : ImplicitOps d) (b : BoxImplicitOps d)
    (h : BoxImplicitRefines o (eps : ℝ) b) (a out : Phase (BoxVec d)) (z : Phase (Vec d))
    (ha : phaseContains a z) (ho : boxGeneralizedRun p eps b n a = some out) :
    phaseContains out (generalizedRun (eps : ℝ) o n z) := by
  induction n generalizing out with
  | zero =>
    have he : a = out := Option.some.inj ho
    subst out
    exact ha
  | succ n ih =>
    cases hh : boxGeneralizedRun p eps b n a with
    | none => simp [boxGeneralizedRun,hh] at ho
    | some x =>
      have hx := ih x hh
      exact box_generalized_step_sound p eps o b h x out _ hx (by simpa [boxGeneralizedRun,hh] using ho)

/-- Numerical phase update with the same ideal log-uniform draw. A failed
 implicit solve or unresolved comparison is never silently rejected. -/
def boxRiemannianTransition {d : Nat} (p n : Nat) (eps : ℚ) (o : BoxImplicitOps d)
    (H : Phase (BoxVec d) → RatInterval) (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) := do
  let run ← boxGeneralizedRun p eps o n a
  let candidate := boxFlip run
  match gridMH (u.toGrid p) ((H a).toGrid p) ((H candidate).toGrid p) with
  | .accept => some candidate
  | .reject => some a
  | .ambiguous => none

noncomputable def riemannianReference {d : Nat} (n : Nat) (eps : ℝ) (o : ImplicitOps d)
    (H : Phase (Vec d) → ℝ) (z : Phase (Vec d)) (u : ℝ) : Phase (Vec d) :=
  let candidate := flip (generalizedRun eps o n z)
  if u ≤ min 0 (H z-H candidate) then candidate else z

theorem box_riemannian_transition_sound {d : Nat} (p n : Nat) (eps : ℚ) (o : ImplicitOps d) (b : BoxImplicitOps d)
    (h : BoxImplicitRefines o (eps : ℝ) b) (H : Phase (Vec d) → ℝ) (E : Phase (BoxVec d) → RatInterval)
    (he : EnergyOracle H E) (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (u : RatInterval) (ur : ℝ)
    (ha : phaseContains a z) (hu : Contains u.real ur) (ho : boxRiemannianTransition p n eps b E a u = some out) :
    phaseContains out (riemannianReference n (eps : ℝ) o H z ur) := by
  cases hr : boxGeneralizedRun p eps b n a with
  | none => simp [boxRiemannianTransition,hr] at ho
  | some run =>
    let candidate := boxFlip run
    let zr := flip (generalizedRun (eps : ℝ) o n z)
    have hc : phaseContains candidate zr := box_flip_sound _ _ (box_generalized_run_sound p n eps o b h a run z ha hr)
    have hU := rat_to_grid_sound p u ur hu
    have hA := rat_to_grid_sound p (E a) (H z) (he a z ha)
    have hB := rat_to_grid_sound p (E candidate) (H zr) (he candidate zr hc)
    simp only [boxRiemannianTransition,hr,Option.bind_some] at ho
    change (match gridMH (u.toGrid p) ((E a).toGrid p) ((E candidate).toGrid p) with
      | .accept => some candidate | .reject => some a | .ambiguous => none) = some out at ho
    change phaseContains out (if ur ≤ min 0 (H z-H zr) then zr else z)
    cases hd : gridMH (u.toGrid p) ((E a).toGrid p) ((E candidate).toGrid p) with
    | accept =>
      have hp := grid_mh_accept_sound p _ _ _ _ _ _ hU hA hB hd
      simp only [hd,Option.some.injEq] at ho
      rw [← ho,if_pos hp]
      exact hc
    | reject =>
      have hp := grid_mh_reject_sound p _ _ _ _ _ _ hU hA hB hd
      simp only [hd,Option.some.injEq] at ho
      rw [← ho,if_neg (not_le_of_gt hp)]
      exact ha
    | ambiguous => simp [hd] at ho

end AxiomInfer.RMHMC

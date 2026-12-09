import AxiomInfer.MCMC.RMHMC.BranchConstruction

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics
open scoped NNReal

/-- A fixed plan provides the Lipschitz bound on its entire root region.
This is the same contraction used in the branch existence theorem. -/
theorem root_plan_lipschitz {d : Nat} (p : RootPlan d) (F : Vec d → Vec d)
    (hc : 0 ≤ p.contraction) (h : localContractCheck p.domain p.image p.jacobian p.contraction = true)
    (hv : p.Valid F) : LipschitzOnWith ⟨p.contraction,by exact_mod_cast hc⟩ F (rootDomain p.domain) := by
  obtain ⟨D,_,hd,hj⟩ := hv
  have hh : 0 ≤ p.contraction ∧ p.contraction < 1 ∧ ∀ i,
      (p.domain i).lo ≤ (p.image i).lo ∧ (p.image i).hi ≤ (p.domain i).hi ∧
      jacobianRowBound p.jacobian i ≤ p.contraction := of_decide_eq_true h
  apply (root_domain_convex p.domain).lipschitzOnWith_of_nnNorm_fderiv_le (fun x hx => (hd x hx).differentiableAt)
  intro x hx
  rw [(hd x hx).fderiv]
  exact jacobian_norm_bound _ _ _ hc (hj x hx) (fun i => (hh.2.2 i).2.2)

/-- Numerical midpoint iterates are projected onto the SAME root domain.
Projection is not a change of the mathematical implicit equation. -/
def clampRootPoint {d : Nat} (domain : BoxVec d) (x : Fin d → ℚ) : Fin d → ℚ :=
  fun i => max (domain i).lo (min (domain i).hi (x i))

theorem clamp_root_point_mem {d : Nat} (domain : BoxVec d) (x : Fin d → ℚ) :
    (fun i => (clampRootPoint domain x i : ℝ)) ∈ rootDomain domain := by
  apply (root_domain_mem _ _).mpr
  intro i
  change ((domain i).lo : ℝ) ≤ (clampRootPoint domain x i : ℝ) ∧
    (clampRootPoint domain x i : ℝ) ≤ (domain i).hi
  exact ⟨by exact_mod_cast le_max_left (domain i).lo (min (domain i).hi (x i)),
    by exact_mod_cast max_le (domain i).ordered (min_le_left (domain i).hi (x i))⟩

theorem clamp_scalar_error (a : RatInterval) (x : ℚ) (y : ℝ) (hy : Contains a.real y) :
    |((max a.lo (min a.hi x) : ℚ) : ℝ)-y| ≤ |(x : ℝ)-y| := by
  push_cast
  have hl : (a.lo : ℝ) ≤ y := hy.1
  have hu : y ≤ (a.hi : ℝ) := hy.2
  by_cases h1 : (x : ℝ) ≤ (a.lo : ℝ)
  · rw [min_eq_right (h1.trans (hl.trans hu)),max_eq_left h1,abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr (h1.trans hl))]
    linarith
  · by_cases h2 : (a.hi : ℝ) ≤ x
    · rw [min_eq_left h2,max_eq_right (hl.trans hu),abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg (sub_nonneg.mpr (hu.trans h2))]
      linarith
    · rw [min_eq_right (le_of_not_ge h2),max_eq_right (le_of_not_ge h1)]

theorem clamp_root_point_error {d : Nat} (domain : BoxVec d) (x : Fin d → ℚ) (y : Vec d)
    (hy : y ∈ rootDomain domain) :
    dist (fun i => (clampRootPoint domain x i : ℝ)) y ≤ dist (fun i => (x i : ℝ)) y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h := clamp_scalar_error (domain i) (x i) (y i) ((root_domain_mem _ _).mp hy i)
  exact (by simpa only [Real.dist_eq,clampRootPoint] using h :
    dist (clampRootPoint domain x i : ℝ) (y i) ≤ dist (x i : ℝ) (y i)).trans
      ((dist_pi_le_iff dist_nonneg).mp le_rfl i)

def midpointRootStep {d : Nat} (B : BoxVec d → Option (BoxVec d)) (domain : BoxVec d)
    (x : Fin d → ℚ) : Option (Fin d → ℚ) :=
  (B (boxPoint x)).map (fun a => clampRootPoint domain (fun i => (a i).midpoint))

/-- Each numerical step has the contraction error plus the certified
point-evaluation error. Projection preserves the error bound because the
exact root lies in the fixed region. -/
theorem midpoint_root_step_error {d : Nat} (F : Vec d → Vec d) (domain : BoxVec d)
    (B : BoxVec d → Option (BoxVec d)) (k : ℝ≥0) (root : Vec d) (x z : Fin d → ℚ) (e : ℝ)
    (hr : root ∈ rootDomain domain) (hf : F root = root)
    (hx : (fun i => (x i : ℝ)) ∈ rootDomain domain) (hlip : LipschitzOnWith k F (rootDomain domain))
    (hB : ImageOracle F B) (he : 0 ≤ e)
    (hwidth : ∀ a, B (boxPoint x) = some a → ∀ i, ((a i).hi : ℝ)-(a i).lo ≤ 2*e)
    (ho : midpointRootStep B domain x = some z) :
    dist (fun i => (z i : ℝ)) root ≤ (k : ℝ)*dist (fun i => (x i : ℝ)) root+e := by
  cases hb : B (boxPoint x) with
  | none => simp [midpointRootStep,hb] at ho
  | some a =>
    have hz : clampRootPoint domain (fun i => (a i).midpoint) = z := by simpa [midpointRootStep,hb] using ho
    rw [← hz]
    apply (clamp_root_point_error _ _ _ hr).trans
    have hfx := hB _ _ _ (box_point_sound x) hb
    have hm : dist (fun i => ((a i).midpoint : ℝ)) (F (fun i => (x i : ℝ))) ≤ e := by
      apply (dist_pi_le_iff he).mpr
      intro i
      have hh := hwidth a hb i
      have h := hfx i
      change ((a i).lo : ℝ) ≤ F (fun j => (x j : ℝ)) i ∧ F (fun j => (x j : ℝ)) i ≤ (a i).hi at h
      rw [Real.dist_eq,abs_le]
      simp only [RatInterval.midpoint,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
      constructor <;> linarith [h.1,h.2]
    have hLip := hlip.dist_le_mul _ hx _ hr
    rw [hf] at hLip
    exact (dist_triangle _ (F (fun i => (x i : ℝ))) _).trans (by linarith)

def midpointRootRun {d : Nat} (B : BoxVec d → Option (BoxVec d)) (domain : BoxVec d) :
    Nat → (Fin d → ℚ) → Option (Fin d → ℚ)
  | 0,x => some (clampRootPoint domain x)
  | n+1,x => do
    let y ← midpointRootRun B domain n x
    midpointRootStep B domain y

/-- A successful bounded iteration has geometric convergence to the
fixed point up to the explicit numerical error floor e/(1-k). -/
theorem midpoint_root_run_error {d : Nat} (F : Vec d → Vec d) (B : BoxVec d → Option (BoxVec d))
    (domain : BoxVec d) (k : ℝ≥0) (root : Vec d) (x : Fin d → ℚ) (e : ℝ)
    (hr : root ∈ rootDomain domain) (hf : F root = root) (hk : k < 1)
    (hlip : LipschitzOnWith k F (rootDomain domain)) (hB : ImageOracle F B) (he : 0 ≤ e)
    (hwidth : ∀ y, (fun i => (y i : ℝ)) ∈ rootDomain domain →
       ∀ a, B (boxPoint y) = some a → ∀ i, ((a i).hi : ℝ)-(a i).lo ≤ 2*e)
    (n : Nat) (z : Fin d → ℚ) (ho : midpointRootRun B domain n x = some z) :
    (fun i => (z i : ℝ)) ∈ rootDomain domain ∧
    dist (fun i => (z i : ℝ)) root ≤ (k : ℝ)^n*dist (fun i => (x i : ℝ)) root+e/(1-(k : ℝ)) := by
  have hk0 : 0 ≤ (k : ℝ) := k.property
  have hk1 : (k : ℝ) < 1 := by exact_mod_cast hk
  have hflo : 0 ≤ e/(1-(k : ℝ)) := div_nonneg he (sub_nonneg.mpr hk1.le)
  induction n generalizing z with
  | zero =>
    have hz : clampRootPoint domain x = z := Option.some.inj ho
    rw [← hz]
    refine ⟨clamp_root_point_mem _ _,?_⟩
    simpa using (clamp_root_point_error domain x root hr).trans (le_add_of_nonneg_right hflo)
  | succ n ih =>
    cases hy : midpointRootRun B domain n x with
    | none => simp [midpointRootRun,hy] at ho
    | some y =>
      have hs : midpointRootStep B domain y = some z := by simpa [midpointRootRun,hy] using ho
      obtain ⟨hym,hyb⟩ := ih y hy
      have hstep := midpoint_root_step_error F domain B k root y z e hr hf hym hlip hB he (hwidth y hym) hs
      have hz : (fun i => (z i : ℝ)) ∈ rootDomain domain := by
        cases h : B (boxPoint y) with
        | none => simp [midpointRootStep,h] at hs
        | some a =>
          have hEq : clampRootPoint domain (fun i => (a i).midpoint) = z := by simpa [midpointRootStep,h] using hs
          rw [← hEq]
          exact clamp_root_point_mem _ _
      refine ⟨hz,hstep.trans ?_⟩
      have ht := mul_le_mul_of_nonneg_left hyb hk0
      have hfloor : (k : ℝ)*(e/(1-(k : ℝ)))+e = e/(1-(k : ℝ)) := by
        field_simp [ne_of_gt (sub_pos.mpr hk1)] <;> ring
      rw [pow_succ]
      calc
        _ ≤ (k : ℝ)*((k : ℝ)^n*dist (fun i => (x i : ℝ)) root+e/(1-(k : ℝ)))+e := by linarith
        _ = _ := by rw [mul_add,add_assoc,hfloor]; ring

/-- Final residual certification is independent of the approximate
iteration path. The estimate must remain in the certified domain. -/
def residualRootRefine {d : Nat} (p : RootPlan d) (B : BoxVec d → Option (BoxVec d))
    (n : Nat) (x : Fin d → ℚ) : Option (BoxVec d) := do
  if !(localContractCheck p.domain p.image p.jacobian p.contraction) then none else do
    let z ← midpointRootRun B p.domain n x
    let fx ← B (boxPoint z)
    vectorRootBox z p.contraction fx

theorem residual_root_refine_sound {d : Nat} (p : RootPlan d) (F : Vec d → Vec d)
    (B : BoxVec d → Option (BoxVec d)) (hv : p.Valid F) (hB : ImageOracle F B)
    (n : Nat) (x : Fin d → ℚ) (out : BoxVec d) (ho : residualRootRefine p B n x = some out) :
    ∃! y : {x // x ∈ rootDomain p.domain}, F y.val = y.val ∧ boxContains out y.val := by
  have hmem : ∀ n z, midpointRootRun B p.domain n x = some z → (fun i => (z i : ℝ)) ∈ rootDomain p.domain := by
    intro j z hj
    cases j with
    | zero => rw [← Option.some.inj hj]; exact clamp_root_point_mem _ _
    | succ j =>
      cases hprev : midpointRootRun B p.domain j x with
      | none => simp [midpointRootRun,hprev] at hj
      | some y =>
        cases hh : B (boxPoint y) with
        | none => simp [midpointRootRun,hprev,midpointRootStep,hh] at hj
        | some a =>
          have he : clampRootPoint p.domain (fun i => (a i).midpoint) = z := by simpa [midpointRootRun,hprev,midpointRootStep,hh] using hj
          rw [← he]; exact clamp_root_point_mem _ _
  by_cases hc : localContractCheck p.domain p.image p.jacobian p.contraction = true
  · have hh : 0 ≤ p.contraction ∧ p.contraction < 1 ∧ ∀ i,
      (p.domain i).lo ≤ (p.image i).lo ∧ (p.image i).hi ≤ (p.domain i).hi ∧
      jacobianRowBound p.jacobian i ≤ p.contraction := of_decide_eq_true hc
    let k : ℝ≥0 := ⟨p.contraction,by exact_mod_cast hh.1⟩
    have hk : k < 1 := by change (p.contraction : ℝ) < 1; exact_mod_cast hh.2.1
    have hl := root_plan_lipschitz p F hh.1 hc hv
    obtain ⟨D,hi,hd,hj⟩ := hv
    have hm := local_check_maps _ _ _ _ F hc hi
    have hct : ContractingWith k (hm.restrict F _ _) := by
      refine ⟨hk,?_⟩
      apply LipschitzWith.of_dist_le_mul
      intro a b
      exact hl.dist_le_mul a.val a.property b.val b.property
    obtain ⟨root,hr,hu⟩ := local_check_root_exists_unique _ _ _ _ F D hc hi hd hj
    cases hz : midpointRootRun B p.domain n x with
    | none => simp [residualRootRefine,hc,hz] at ho
    | some z =>
      cases hfx : B (boxPoint z) with
      | none => simp [residualRootRefine,hc,hz,hfx] at ho
      | some fx =>
        have hbox : vectorRootBox z p.contraction fx = some out := by simpa [residualRootRefine,hc,hz,hfx] using ho
        have hs := local_vector_root_box_sound F (rootDomain p.domain) hm k hct z root.val (hmem n z hz) root.property hr
          p.contraction fx out rfl (hB _ _ _ (box_point_sound z) hfx) hbox
        exact ⟨root,⟨hr,hs⟩,fun y hy => hu y hy.1⟩
  · simp [residualRootRefine,hc] at ho

end AxiomInfer.RMHMC

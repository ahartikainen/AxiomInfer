import AxiomInfer.MCMC.RMHMC.GuardedNumerical
import AxiomInfer.MCMC.RMHMC.GuardExclusion
import Mathlib.Topology.Constructions

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics MeasureTheory

/-- Strict image inclusion is needed to identify the selected branch with
its smooth local chart. Non-strict inclusion is enough for Banach, but
not enough for the interior-root hypothesis of StableBranch. -/
def strictRootCheck {d : Nat} (p : RootPlan d) : Bool :=
  localContractCheck p.domain p.image p.jacobian p.contraction &&
  decide (∀ i, (p.domain i).lo < (p.image i).lo ∧ (p.image i).hi < (p.domain i).hi)

theorem root_domain_interior {d : Nat} (a : BoxVec d) (x : Vec d)
    (h : ∀ i, ((a i).lo : ℝ) < x i ∧ x i < (a i).hi) : x ∈ interior (rootDomain a) := by
  have he : rootDomain a = Set.pi Set.univ (fun i : Fin d => Set.Icc ((a i).lo : ℝ) (a i).hi) := by
    ext y; simp [rootDomain, Set.mem_Icc]
  rw [he, interior_pi_set Set.finite_univ]
  simp only [Set.mem_pi, Set.mem_univ, true_implies, interior_Icc, Set.mem_Ioo]
  exact h

theorem strict_image_inside {d : Nat} (p : RootPlan d) (h : strictRootCheck p = true)
    (x : Vec d) (hx : boxContains p.image x) : x ∈ interior (rootDomain p.domain) := by
  have hc : ∀ i, (p.domain i).lo < (p.image i).lo ∧ (p.image i).hi < (p.domain i).hi :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  apply root_domain_interior
  intro i
  exact ⟨(by exact_mod_cast (hc i).1 : ((p.domain i).lo : ℝ) < (p.image i).lo).trans_le (hx i).1,
    (hx i).2.trans_lt (by exact_mod_cast (hc i).2 : ((p.image i).hi : ℝ) < (p.domain i).hi)⟩

/-- A strict certificate supplies existence, an interior root, and
uniqueness in the fixed region. No root selector is assumed. -/
theorem strict_plan_root {d : Nat} (p : RootPlan d) (F : Vec d → Vec d)
    (h : strictRootCheck p = true) (hv : p.Valid F) :
    ∃ x ∈ interior (rootDomain p.domain), F x = x ∧
      ∀ y ∈ rootDomain p.domain, F y = y → y = x := by
  obtain ⟨D,hi,hd,hj⟩ := hv
  have hc := (Bool.and_eq_true_iff.mp h).1
  obtain ⟨x,hx,hu⟩ := local_check_root_exists_unique _ _ _ _ F D hc hi hd hj
  refine ⟨x.val,strict_image_inside p h _ (hx ▸ hi x.val x.property),hx,?_⟩
  intro y hy hyf
  exact congrArg Subtype.val (hu ⟨y,hy⟩ hyf)

theorem strict_plan_derivative_bound {d : Nat} (p : RootPlan d) (F : Vec d → Vec d)
    (h : strictRootCheck p = true) (hv : p.Valid F) (x : Vec d) (hx : x ∈ rootDomain p.domain)
    (D : VecDerivative d) (hd : HasFDerivAt F D x) : ‖D‖ < 1 := by
  obtain ⟨E,_,he,hj⟩ := hv
  have heq : D = E x := hd.unique (he x hx)
  have hc : 0 ≤ p.contraction ∧ p.contraction < 1 ∧ ∀ i,
      (p.domain i).lo ≤ (p.image i).lo ∧ (p.image i).hi ≤ (p.domain i).hi ∧
      jacobianRowBound p.jacobian i ≤ p.contraction := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  rw [heq]
  exact (jacobian_norm_bound _ _ _ hc.1 (hj x hx) (fun i => (hc.2.2 i).2.2)).trans_lt (by exact_mod_cast hc.2.1)

theorem kick_root_derivative {d : Nat} (force velocity : Vec d → Vec d → Vec d)
    (eps : ℝ) (q p r : Vec d) (b : LocalHamiltonianBlocks force velocity q r) :
    HasFDerivAt (kickMap force eps q p) (-(eps/2) • b.B) r := by
  have hf := b.forceDerivative.hasFDerivAt.comp r (hasFDerivAt_const q r |>.prodMk (hasFDerivAt_id r))
  have he : (blockDerivative b.A b.B).comp ((0 : VecDerivative d).prod (ContinuousLinearMap.id ℝ (Vec d))) = b.B := by
    ext v i; simp [blockDerivative]
  rw [he] at hf
  simpa [kickMap,sub_eq_add_neg] using (hasFDerivAt_const p r).sub (hf.const_smul (eps/2))

theorem drift_root_derivative {d : Nat} (force velocity : Vec d → Vec d → Vec d)
    (eps : ℝ) (q r Q : Vec d) (b : LocalHamiltonianBlocks force velocity Q r) :
    HasFDerivAt (driftMap velocity eps q r) ((eps/2) • b.Bt) Q := by
  have hqr : HasFDerivAt (fun x : Vec d => (x,r)) ((ContinuousLinearMap.id ℝ (Vec d)).prod (0 : VecDerivative d)) Q :=
    (hasFDerivAt_id Q).prodMk (hasFDerivAt_const r Q)
  have hv := b.velocityDerivative.hasFDerivAt.comp Q hqr
  have he : (blockDerivative b.Bt b.C).comp ((ContinuousLinearMap.id ℝ (Vec d)).prod (0 : VecDerivative d)) = b.Bt := by
    ext v i; simp [blockDerivative]
  rw [he] at hv
  have h := (hasFDerivAt_const q Q).add (((hasFDerivAt_const (velocity q r) Q).add hv).const_smul (eps/2))
  convert h using 1
  · funext x i; rfl
  · simp

/-- Uniform plans apply to every phase point in a fixed admitted set.
The drift certificate covers every intermediate momentum in the kick
region; it is not selected after examining a random approximate root. -/
structure UniformBranchCertificate {d : Nat} (force velocity : Vec d → Vec d → Vec d) (eps : ℝ) where
  admitted : Set (Phase (Vec d))
  measurableAdmitted : MeasurableSet admitted
  kick : RootPlan d
  drift : RootPlan d
  strictKick : strictRootCheck kick = true
  strictDrift : strictRootCheck drift = true
  kickValid : ∀ z ∈ admitted, kick.Valid (kickMap force eps z.1 z.2)
  driftValid : ∀ z ∈ admitted, ∀ r ∈ rootDomain kick.domain, drift.Valid (driftMap velocity eps z.1 r)
  blocks : ∀ q r, LocalHamiltonianBlocks force velocity q r

noncomputable def certifiedRoot {d : Nat} (p : RootPlan d) (F : Vec d → Vec d)
    (h : strictRootCheck p = true) (hv : p.Valid F) : Vec d := Classical.choose (strict_plan_root p F h hv)

theorem certified_root_spec {d : Nat} (p : RootPlan d) (F : Vec d → Vec d)
    (h : strictRootCheck p = true) (hv : p.Valid F) :
    certifiedRoot p F h hv ∈ interior (rootDomain p.domain) ∧ F (certifiedRoot p F h hv) = certifiedRoot p F h hv ∧
    ∀ y ∈ rootDomain p.domain, F y = y → y = certifiedRoot p F h hv :=
  Classical.choose_spec (strict_plan_root p F h hv)

noncomputable def UniformBranchCertificate.half {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (c : UniformBranchCertificate force velocity eps) (z : Phase (Vec d)) : Vec d := by
  classical
  exact if hz : z ∈ c.admitted then certifiedRoot c.kick _ c.strictKick (c.kickValid z hz) else 0

theorem uniform_half_spec {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (c : UniformBranchCertificate force velocity eps) (z : Phase (Vec d)) (hz : z ∈ c.admitted) :
    c.half z ∈ interior (rootDomain c.kick.domain) ∧ kickMap force eps z.1 z.2 (c.half z) = c.half z ∧
      ∀ y ∈ rootDomain c.kick.domain, kickMap force eps z.1 z.2 y = y → y = c.half z := by
  classical
  simpa [UniformBranchCertificate.half,hz] using certified_root_spec c.kick _ c.strictKick (c.kickValid z hz)

noncomputable def UniformBranchCertificate.position {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (c : UniformBranchCertificate force velocity eps) (z : Phase (Vec d)) : Vec d := by
  classical
  exact if hz : z ∈ c.admitted then certifiedRoot c.drift _ c.strictDrift
    (c.driftValid z hz (c.half z) (interior_subset (uniform_half_spec c z hz).1)) else 0

theorem uniform_position_spec {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (c : UniformBranchCertificate force velocity eps) (z : Phase (Vec d)) (hz : z ∈ c.admitted) :
    c.position z ∈ interior (rootDomain c.drift.domain) ∧ driftMap velocity eps z.1 (c.half z) (c.position z) = c.position z ∧
      ∀ y ∈ rootDomain c.drift.domain, driftMap velocity eps z.1 (c.half z) y = y → y = c.position z := by
  classical
  simpa [UniformBranchCertificate.position,hz] using certified_root_spec c.drift _ c.strictDrift
    (c.driftValid z hz (c.half z) (interior_subset (uniform_half_spec c z hz).1))

/-- Construct the mathematical branch from two uniform certificates.
Existence, interior, uniqueness and contraction are all derived. -/
noncomputable def UniformBranchCertificate.toStableBranch {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (c : UniformBranchCertificate force velocity eps) : StableBranch force velocity eps where
  admitted := c.admitted
  measurableAdmitted := c.measurableAdmitted
  kickRegion := rootDomain c.kick.domain
  driftRegion := rootDomain c.drift.domain
  half := c.half
  position := c.position
  kick := fun z hz => (uniform_half_spec c z hz).2.1
  drift := fun z hz => (uniform_position_spec c z hz).2.1
  kickInterior := fun z hz => (uniform_half_spec c z hz).1
  driftInterior := fun z hz => (uniform_position_spec c z hz).1
  kickUnique := fun z hz a ha b hb ea eb => ((uniform_half_spec c z hz).2.2 a ha ea).trans ((uniform_half_spec c z hz).2.2 b hb eb).symm
  driftUnique := fun z hz a ha b hb ea eb => ((uniform_position_spec c z hz).2.2 a ha ea).trans ((uniform_position_spec c z hz).2.2 b hb eb).symm
  blocks := fun z _ => c.blocks z.1 (c.half z)
  finalBlocks := fun z _ => c.blocks (c.position z) (c.half z)
  kickContraction := fun z hz => strict_plan_derivative_bound c.kick _ c.strictKick (c.kickValid z hz) _
    (interior_subset (uniform_half_spec c z hz).1) _ (kick_root_derivative force velocity eps z.1 z.2 _ (c.blocks z.1 (c.half z)))
  driftContraction := fun z hz => strict_plan_derivative_bound c.drift _ c.strictDrift
    (c.driftValid z hz _ (interior_subset (uniform_half_spec c z hz).1)) _
    (interior_subset (uniform_position_spec c z hz).1) _ (drift_root_derivative force velocity eps z.1 _ _ (c.blocks (c.position z) (c.half z)))

/-- A fixed rectangular admission domain has an executable classifier.
Boundary overlap is unresolved, not a certificate of exclusion. -/
def phaseDomain {d : Nat} (a : Phase (BoxVec d)) : Set (Phase (Vec d)) :=
  rootDomain a.1 ×ˢ rootDomain a.2

theorem phase_domain_mem {d : Nat} (a : Phase (BoxVec d)) (z : Phase (Vec d)) :
    z ∈ phaseDomain a ↔ phaseContains a z := by
  exact and_congr (root_domain_mem _ _) (root_domain_mem _ _)

theorem phase_domain_measurable {d : Nat} (a : Phase (BoxVec d)) : MeasurableSet (phaseDomain a) :=
  (root_domain_closed a.1).measurableSet.prod (root_domain_closed a.2).measurableSet

def classifyPhaseDomain {d : Nat} (domain a : Phase (BoxVec d)) : Option Bool :=
  if boxSubset a.1 domain.1 && boxSubset a.2 domain.2 then some true
  else if phaseSeparated a domain then some false else none

theorem classify_phase_domain_sound {d : Nat} (domain : Phase (BoxVec d)) :
    BranchDomainOracle (phaseDomain domain) (classifyPhaseDomain domain) := by
  intro a z flag hz h
  unfold classifyPhaseDomain at h
  by_cases hs : (boxSubset a.1 domain.1 && boxSubset a.2 domain.2) = true
  · simp [hs] at h
    subst flag
    exact iff_of_true rfl ⟨box_subset_sound _ _ _ (Bool.and_eq_true_iff.mp hs).1 hz.1,
      box_subset_sound _ _ _ (Bool.and_eq_true_iff.mp hs).2 hz.2⟩
  · simp [hs] at h
    obtain ⟨he,rfl⟩ := h
    exact iff_of_false (by decide) (fun hm => phase_separated_ne _ _ _ _ hz ((phase_domain_mem _ _).mp hm) he rfl)

end AxiomInfer.RMHMC

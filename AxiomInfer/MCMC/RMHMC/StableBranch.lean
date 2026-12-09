import AxiomInfer.MCMC.RMHMC.LocalDifferential
import AxiomInfer.MCMC.RMHMC.ReversibleDomain

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- A fixed choice of local uniqueness regions defines a branch policy.
The regions need not contain all solutions or all phase points. On the
admissible set the chosen roots are interior to the fixed regions. This
strict condition permits the local implicit charts to be identified with
the selected roots, even at boundaries of the admissible set. -/
structure StableBranch {d : Nat} (force velocity : Vec d → Vec d → Vec d) (eps : ℝ) where
  admitted : Set (Phase (Vec d))
  measurableAdmitted : MeasurableSet admitted
  kickRegion : Set (Vec d)
  driftRegion : Set (Vec d)
  half : Phase (Vec d) → Vec d
  position : Phase (Vec d) → Vec d
  kick : ∀ z ∈ admitted, kickMap force eps z.1 z.2 (half z) = half z
  drift : ∀ z ∈ admitted, driftMap velocity eps z.1 (half z) (position z) = position z
  kickInterior : ∀ z ∈ admitted, half z ∈ interior kickRegion
  driftInterior : ∀ z ∈ admitted, position z ∈ interior driftRegion
  kickUnique : ∀ z ∈ admitted, ∀ a ∈ kickRegion, ∀ b ∈ kickRegion,
    kickMap force eps z.1 z.2 a = a → kickMap force eps z.1 z.2 b = b → a = b
  driftUnique : ∀ z ∈ admitted, ∀ a ∈ driftRegion, ∀ b ∈ driftRegion,
    driftMap velocity eps z.1 (half z) a = a → driftMap velocity eps z.1 (half z) b = b → a = b
  blocks : ∀ z ∈ admitted, LocalHamiltonianBlocks force velocity z.1 (half z)
  finalBlocks : ∀ z ∈ admitted, LocalHamiltonianBlocks force velocity (position z) (half z)
  kickContraction : ∀ z (hz : z ∈ admitted), ‖(-(eps/2)) • (blocks z hz).B‖ < 1
  driftContraction : ∀ z (hz : z ∈ admitted), ‖(eps/2) • (finalBlocks z hz).Bt‖ < 1

noncomputable def StableBranch.rawStep {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (z : Phase (Vec d)) : Phase (Vec d) :=
  (b.position z,b.half z - (eps/2) • force (b.position z) (b.half z))

noncomputable def StableBranch.step {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) : Phase (Vec d) → Phase (Vec d) := by
  classical
  exact b.admitted.piecewise b.rawStep id

theorem stable_branch_step_on {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) {z : Phase (Vec d)} (hz : z ∈ b.admitted) : b.step z = b.rawStep z := by
  classical
  simp [StableBranch.step,Set.piecewise,hz]

/-- Identify the selected roots with the smooth local chart using the
fixed uniqueness regions and strict interior certificates. No derivative
of a globally chosen root selector, and no global uniqueness, is assumed. -/
theorem stable_branch_derivative {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (z : Phase (Vec d)) (hz : z ∈ b.admitted) :
    ∃ D : PhaseDerivative d, HasFDerivWithinAt b.step D b.admitted z ∧ PreservesOmega D := by
  let s : LocalStep force velocity eps z := ⟨b.half z,b.position z,b.kick z hz,b.drift z hz⟩
  obtain ⟨r,T,R,D,hr0,hT0,hr,hT,hOmega,hEq,hFinal,_⟩ :=
    local_generalized_chart force velocity eps z s (b.blocks z hz) (b.finalBlocks z hz)
      (b.kickContraction z hz) (b.driftContraction z hz)
  have hri : r z ∈ interior b.kickRegion := by rw [hr0]; exact b.kickInterior z hz
  have hqi : (T z).1 ∈ interior b.driftRegion := by rw [hT0]; exact b.driftInterior z hz
  have hrNear : ∀ᶠ x in 𝓝 z, r x ∈ interior b.kickRegion :=
    hr.continuousAt.eventually (isOpen_interior.mem_nhds hri)
  have hqNear : ∀ᶠ x in 𝓝 z, (T x).1 ∈ interior b.driftRegion :=
    (continuous_fst.continuousAt.comp hT.continuousAt).eventually (isOpen_interior.mem_nhds hqi)
  have hAgree : b.step =ᶠ[𝓝[b.admitted] z] T := by
    filter_upwards [self_mem_nhdsWithin,hrNear.filter_mono nhdsWithin_le_nhds,
      hqNear.filter_mono nhdsWithin_le_nhds,hEq.filter_mono nhdsWithin_le_nhds] with x hx hkr hdr heq
    have hrx : r x = b.half x := b.kickUnique x hx _ (interior_subset hkr) _
      (interior_subset (b.kickInterior x hx)) heq.1 (b.kick x hx)
    have hqx : (T x).1 = b.position x := b.driftUnique x hx _ (interior_subset hdr) _
      (interior_subset (b.driftInterior x hx)) (by simpa only [hrx] using heq.2) (b.drift x hx)
    rw [stable_branch_step_on b hx]
    apply Prod.ext
    · exact hqx.symm
    · simp [StableBranch.rawStep,hFinal,hrx,hqx]
  exact ⟨D,hT.hasFDerivWithinAt.congr_of_eventuallyEq hAgree (hAgree.eq_of_nhdsWithin hz),hOmega⟩

theorem stable_branch_measurable {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) : Measurable b.step := by
  classical
  have hc : ContinuousOn b.rawStep b.admitted := by
    intro z hz
    obtain ⟨D,hD,_⟩ := stable_branch_derivative b z hz
    exact (hD.congr' (fun x hx => (stable_branch_step_on b hx).symm) hz).continuousWithinAt
  exact hc.measurable_piecewise continuous_id.continuousOn b.measurableAdmitted

/-- Compose a finite number of steps. A trajectory is admitted only if
all pre-step states lie in the branch domain. This is a fixed trajectory
length, not a state-dependent early-stop proposal. -/
noncomputable def stableRun {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) : Nat → Phase (Vec d) → Phase (Vec d)
  | 0 => id
  | n+1 => b.step ∘ stableRun b n

noncomputable def stableRunDomain {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) : Nat → Set (Phase (Vec d))
  | 0 => Set.univ
  | n+1 => stableRunDomain b n ∩ (stableRun b n) ⁻¹' b.admitted

theorem stable_run_measurable {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) : Measurable (stableRun b n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact (stable_branch_measurable b).comp ih

theorem stable_run_domain_measurable {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) : MeasurableSet (stableRunDomain b n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact ih.inter (stable_run_measurable b n b.measurableAdmitted)

theorem stable_run_symplectic {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (z : Phase (Vec d)) (hz : z ∈ stableRunDomain b n) :
    ∃ D : PhaseDerivative d, HasFDerivWithinAt (stableRun b n) D (stableRunDomain b n) z ∧ PreservesOmega D := by
  induction n with
  | zero => exact ⟨ContinuousLinearMap.id ℝ _,hasFDerivAt_id z |>.hasFDerivWithinAt,fun _ _ => rfl⟩
  | succ n ih =>
    have h : z ∈ stableRunDomain b n ∧ stableRun b n z ∈ b.admitted := hz
    obtain ⟨D,hD,hS⟩ := ih h.1
    obtain ⟨E,hE,hT⟩ := stable_branch_derivative b (stableRun b n z) h.2
    exact ⟨E.comp D,hE.comp z (hD.mono Set.inter_subset_left) (fun _ hx => hx.2),
      fun u v => (hT (D u) (D v)).trans (hS u v)⟩

noncomputable def phaseFlipLinear (d : Nat) : PhaseDerivative d :=
  (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).prod (-(ContinuousLinearMap.snd ℝ (Vec d) (Vec d)))

theorem phase_flip_det_abs (d : Nat) : |(phaseFlipLinear d).det| = 1 := by
  have he : (phaseFlipLinear d).toLinearMap.comp (phaseFlipLinear d).toLinearMap = LinearMap.id := by
    ext x <;> simp [phaseFlipLinear]
  have h := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at h
  change (phaseFlipLinear d).det * (phaseFlipLinear d).det = 1 at h
  rcases mul_self_eq_one_iff.mp h with h | h <;> simp [h]

noncomputable def stableProposal {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) : Phase (Vec d) → Phase (Vec d) :=
  flip ∘ stableRun b n

theorem stable_proposal_measurable {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) : Measurable (stableProposal b n) :=
  (phaseFlipLinear d).continuous.measurable.comp (stable_run_measurable b n)

theorem stable_proposal_jacobian {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (z : Phase (Vec d)) (hz : z ∈ stableRunDomain b n) :
    ∃ D : PhaseDerivative d, HasFDerivWithinAt (stableProposal b n) D (stableRunDomain b n) z ∧ |D.det| = 1 := by
  obtain ⟨D,hD,hS⟩ := stable_run_symplectic b n z hz
  let E := phaseFlipLinear d
  refine ⟨E.comp D,E.hasFDerivAt.comp_hasFDerivWithinAt z hD,?_⟩
  change |LinearMap.det (E.toLinearMap.comp D.toLinearMap)| = 1
  rw [LinearMap.det_comp,abs_mul]
  change |E.det| * |D.det| = 1
  rw [phase_flip_det_abs,symplectic_det_one _ hS]
  norm_num

/-- Guarded RMHMC volume theorem for actual selected local branches and
fixed-length trajectories. Local root differentiability and the unit
Jacobian are derived, not additional assumptions about the proposal. -/
theorem stable_guarded_preserves_volume {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) :
    MeasurePreserving (guardedProposal (stableProposal b n) (stableRunDomain b n))
      ((volume : Measure (Vec d)).prod volume) ((volume : Measure (Vec d)).prod volume) := by
  classical
  let P := stableProposal b n
  let A := stableRunDomain b n
  let S := roundTripDomain P A
  have h : ∀ z ∈ S, ∃ D : PhaseDerivative d, HasFDerivWithinAt P D S z ∧ |D.det| = 1 := by
    intro z hz
    obtain ⟨D,hD,hdet⟩ := stable_proposal_jacobian b n z hz.1
    exact ⟨D,hD.mono (fun _ hx => hx.1),hdet⟩
  let D : Phase (Vec d) → PhaseDerivative d := fun z => if hz : z ∈ S then Classical.choose (h z hz) else 0
  apply guarded_proposal_preserves_volume P A (stable_proposal_measurable b n) (stable_run_domain_measurable b n) D
  · intro z hz
    change z ∈ S at hz
    change HasFDerivWithinAt P (D z) S z
    rw [show D z = Classical.choose (h z hz) by exact dif_pos hz]
    exact (Classical.choose_spec (h z hz)).1
  · intro z hz
    change z ∈ S at hz
    rw [show D z = Classical.choose (h z hz) by exact dif_pos hz]
    exact (Classical.choose_spec (h z hz)).2

/-- The guarded phase MH law, with all derivative and inverse requirements
on the proposal discharged by the selected local branch conditions. -/
theorem stable_guarded_invariant {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ) (hH : Measurable H) (c : ℝ) :
    (Continuous.involutiveMH (boltzmannWeight H c) (boltzmann_measurable H hH c)
      (guardedProposal (stableProposal b n) (stableRunDomain b n))
      (guarded_proposal_measurable _ _ (stable_proposal_measurable b n) (stable_run_domain_measurable b n))).Invariant
      (((volume : Measure (Vec d)).prod volume).withDensity (boltzmannWeight H c)) := by
  apply Continuous.involutive_mh_invariant _ _ _ (boltzmann_finite _ _)
  · exact stable_guarded_preserves_volume b n
  · exact guarded_proposal_involutive _ _

end AxiomInfer.RMHMC

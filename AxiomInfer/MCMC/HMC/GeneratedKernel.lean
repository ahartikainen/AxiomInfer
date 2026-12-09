import AxiomInfer.MCMC.HMC.GeneratedMomentum

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AxiomInfer.HMC

open MeasureTheory ProbabilityTheory AxiomInfer.Probability Set
open scoped ENNReal NNReal ProbabilityTheory

/-- The probability-domain branch with a uniform draw is equivalent to
its two-point probability kernel, including the holding mass. -/
theorem uniform_threshold_mass (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    openUniform (Iic a) = ENNReal.ofReal a := by
  rw [openUniform,Measure.restrict_apply measurableSet_Iic]
  have he : Iic a ∩ Ioc 0 1 = Ioc 0 a := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    constructor
    · rintro ⟨h,h0,h1⟩; exact ⟨h0,h⟩
    · rintro ⟨h0,h⟩; exact ⟨h,h0,h.trans ha1⟩
  rw [he,Real.volume_Ioc,sub_zero]

theorem uniform_branch_law {S : Type*} [MeasurableSpace S] (x y : S) (a : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    openUniform.map (fun u => if u ≤ a then y else x) =
      ENNReal.ofReal a • Measure.dirac y + (1-ENNReal.ofReal a) • Measure.dirac x := by
  classical
  letI := open_uniform_probability
  have hm : Measurable (fun u : ℝ => if u ≤ a then y else x) :=
    measurable_const.ite measurableSet_Iic measurable_const
  have hmass := uniform_threshold_mass a ha ha1
  have hcompl : openUniform (Iic a)ᶜ = 1-ENNReal.ofReal a := by
    rw [measure_compl measurableSet_Iic (measure_ne_top _ _),measure_univ,hmass]
  have hsum : ENNReal.ofReal a + (1-ENNReal.ofReal a) = 1 :=
    add_tsub_cancel_of_le (by simpa using ENNReal.ofReal_le_ofReal ha1)
  ext s hs
  rw [Measure.map_apply hm hs,Measure.add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.dirac_apply' _ hs,Measure.dirac_apply' _ hs]
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · have he : (fun u : ℝ => if u ≤ a then y else x) ⁻¹' s = univ := by ext u; by_cases h : u ≤ a <;> simp [h,hx,hy]
    rw [he,measure_univ]
    simpa [hx,hy] using hsum.symm
  · have he : (fun u : ℝ => if u ≤ a then y else x) ⁻¹' s = (Iic a)ᶜ := by
      ext u
      change (if u ≤ a then y else x) ∈ s ↔ ¬ u ≤ a
      by_cases h : u ≤ a <;> simp [h,hx,hy]
    rw [he,hcompl]
    simp [hx,hy]
  · have he : (fun u : ℝ => if u ≤ a then y else x) ⁻¹' s = Iic a := by ext u; by_cases h : u ≤ a <;> simp [h,hx,hy]
    rw [he,hmass]
    simp [hx,hy]
  · have he : (fun u : ℝ => if u ≤ a then y else x) ⁻¹' s = ∅ := by ext u; by_cases h : u ≤ a <;> simp [h,hx,hy]
    rw [he,measure_empty]
    simp [hx,hy]

/-- The numerical log comparison is exactly the probability-domain
comparison on the support of the uniform source. -/
theorem log_uniform_branch_ae (c : ℝ) (hc : c ≤ 0) :
    ∀ᵐ u ∂openUniform, (Real.log u ≤ c ↔ u ≤ Real.exp c) := by
  have h : ∀ᵐ u ∂openUniform, u ∈ Ioc 0 1 := by
    unfold openUniform
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [h] with u hu
  exact Real.log_le_iff_le_exp hu.1

/-- A direct uniform-driven phase update. Its law equals the exact
Hamiltonian kernel, not just a pointwise acceptance inequality. -/
theorem reference_uniform_phase_law {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (steps : Nat) (c : ℝ) (hc : 0 < c) (z : Phase (Vec d)) :
    openUniform.map (fun u => referenceTransition (halfKick eps grad) (fullDrift eps velocity)
      (energy model velocity) steps z (Real.log u)) = phaseKernel model hm grad velocity hg hv eps steps c z := by
  let T := trajectoryProposal eps steps grad velocity
  let E := energy model velocity
  let a := Real.exp (logAcceptance (E z) (E (T z)))
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (logAcceptance_nonpos _ _)
  have he : (fun u => referenceTransition (halfKick eps grad) (fullDrift eps velocity)
      (energy model velocity) steps z (Real.log u)) =ᵐ[openUniform]
      (fun u => if u ≤ a then T z else z) := by
    filter_upwards [log_uniform_branch_ae (logAcceptance (E z) (E (T z))) (logAcceptance_nonpos _ _)] with u hu
    change (if Real.log u ≤ logAcceptance (E z) (E (T z)) then T z else z) = _
    by_cases h : u ≤ a
    · rw [if_pos (hu.mpr h),if_pos h]
    · rw [if_neg (fun h' => h (hu.mp h')),if_neg h]
  rw [Measure.map_congr he,uniform_branch_law _ _ _ ha0 ha1]
  unfold phaseKernel Continuous.involutiveMH Continuous.moveOrHold
  change _ = Continuous.involutiveAcceptance (boltzmannWeight E c) T z • Measure.dirac (T z) +
    (1-Continuous.involutiveAcceptance (boltzmannWeight E c) T z) • Measure.dirac z
  rw [boltzmann_acceptance_log E c hc T z]

noncomputable def uniformPosition {d : Nat} (model : Model d) (grad velocity : Vec d → Vec d)
    (eps : ℝ) (steps : Nat) (q : Vec d) (r : Vec d × ℝ) : Vec d :=
  (referenceTransition (halfKick eps grad) (fullDrift eps velocity) (energy model velocity) steps
    (q,r.1) (Real.log r.2)).1

theorem uniform_position_measurable {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (steps : Nat) (q : Vec d) : Measurable (uniformPosition model grad velocity eps steps q) := by
  let E := energy model velocity
  let T := trajectoryProposal eps steps grad velocity
  have hE := energy_measurable model velocity hm hv
  have hT := (trajectory_preserves_volume eps steps grad velocity hg hv).measurable
  have hz : Measurable (fun r : Vec d × ℝ => (q,r.1)) := measurable_const.prodMk measurable_fst
  have hA : Measurable (fun r : Vec d × ℝ => min 0 (E (q,r.1)-E (T (q,r.1)))) :=
    measurable_const.min ((hE.comp hz).sub (hE.comp (hT.comp hz)))
  have hcond : MeasurableSet {r : Vec d × ℝ | Real.log r.2 ≤ min 0 (E (q,r.1)-E (T (q,r.1)))} :=
    measurableSet_le (Real.measurable_log.comp measurable_snd) hA
  have hbranch : Measurable (fun r : Vec d × ℝ =>
      if Real.log r.2 ≤ min 0 (E (q,r.1)-E (T (q,r.1))) then T (q,r.1) else (q,r.1)) :=
    (hT.comp hz).ite hcond hz
  exact measurable_fst.comp hbranch

/-- Product of independent momentum and uniform inputs realizes the exact
HMC position kernel. This theorem closes the stochastic transition bridge. -/
theorem reference_uniform_position_law {d : Nat} (model : Model d) (hm : Measurable model.logDensity)
    (grad velocity : Vec d → Vec d) (hg : Measurable grad) (hv : Measurable velocity)
    (eps : ℝ) (steps : Nat) (cQ cP : ℝ) (hcQ : 0 < cQ) (hcP : 0 < cP)
    [IsProbabilityMeasure (momentumLaw velocity cP)] (q : Vec d) :
    ((momentumLaw velocity cP).prod openUniform).map (uniformPosition model grad velocity eps steps q) =
      hmcKernel model hm grad velocity hg hv eps steps cQ cP q := by
  letI := open_uniform_probability
  have hmeas := uniform_position_measurable model hm grad velocity hg hv eps steps q
  ext s hs
  rw [Measure.map_apply hmeas hs,Measure.prod_apply (hs.preimage hmeas),hmcKernel,position_kernel_apply _ _ _ _ hs]
  apply lintegral_congr
  intro p
  let f := fun u => referenceTransition (halfKick eps grad) (fullDrift eps velocity)
      (energy model velocity) steps (q,p) (Real.log u)
  have hf : Measurable f := by
    unfold f referenceTransition
    exact measurable_const.ite (measurableSet_le Real.measurable_log measurable_const) measurable_const
  have he := reference_uniform_phase_law model hm grad velocity hg hv eps steps (cQ*cP) (mul_pos hcQ hcP) (q,p)
  rw [← he,Measure.map_apply hf (hs.preimage measurable_fst)]
  rfl

/-- State-independent exhaustion is a lazy mixture with the identity
kernel. This is safe; treating numerical uncertainty as exhaustion is not. -/
noncomputable def lazyKernel {S : Type*} [MeasurableSpace S] (K : Kernel S S) (a : ℝ≥0∞) : Kernel S S where
  toFun x := a • K x + (1-a) • Measure.dirac x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.add_apply,smul_apply,smul_eq_mul,Measure.dirac_apply' _ hs]
    have hb : Measurable (s.indicator (1 : S → ℝ≥0∞)) := measurable_const.indicator hs
    exact (measurable_const.mul (K.measurable_coe hs)).add (measurable_const.mul hb)

theorem lazy_kernel_markov {S : Type*} [MeasurableSpace S] (K : Kernel S S) [IsMarkovKernel K]
    (a : ℝ≥0∞) (ha : a ≤ 1) : IsMarkovKernel (lazyKernel K a) := by
  constructor
  intro x
  constructor
  change (a • K x + (1-a) • Measure.dirac x) univ = 1
  simp only [Measure.add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact add_tsub_cancel_of_le ha

theorem lazy_kernel_invariant {S : Type*} [MeasurableSpace S] (K : Kernel S S) (π : Measure S)
    (hK : K.Invariant π) (a : ℝ≥0∞) (ha : a ≤ 1) : (lazyKernel K a).Invariant π := by
  unfold Kernel.Invariant
  ext s hs
  rw [Measure.bind_apply hs (lazyKernel K a).aemeasurable]
  have hf : Measurable (fun x => a * K x s) := measurable_const.mul (K.measurable_coe hs)
  have hg : Measurable (fun x => Measure.dirac x s) := by
    simp only [Measure.dirac_apply' _ hs]
    exact measurable_const.indicator hs
  change (∫⁻ x, (a • K x + (1-a) • Measure.dirac x) s ∂π) = π s
  simp only [Measure.add_apply,smul_apply,smul_eq_mul]
  rw [lintegral_add_left hf,lintegral_const_mul a (K.measurable_coe hs),
    lintegral_const_mul (1-a) hg,← Measure.bind_apply hs K.aemeasurable,hK.def]
  simp_rw [Measure.dirac_apply' _ hs]
  rw [lintegral_indicator hs]
  simp only [Pi.one_apply,lintegral_const,Measure.restrict_apply_univ,one_mul]
  rw [← add_mul,add_tsub_cancel_of_le ha,one_mul]

end AxiomInfer.HMC

import AxiomInfer.MCMC.RMHMC.GuardExclusion
import AxiomInfer.MCMC.HMC.RawRefresh

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The guarded kernel's position law integrates the actual conditional
momentum measure at the current position. -/
theorem guarded_conditional_position_apply {S P : Type*} [MeasurableSpace S] [MeasurableSpace P]
    (eta : Kernel S P) [IsMarkovKernel eta] (K : Kernel (S × P) (S × P))
    (q : S) (A : Set S) (hA : MeasurableSet A) :
    conditionalPositionKernel eta K q A = ∫⁻ p, K (q,p) (Prod.fst ⁻¹' A) ∂eta q := by
  unfold conditionalPositionKernel
  rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply' _ measurable_fst _ hA,
    Kernel.comp_apply' _ _ _ (measurable_fst hA), Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    lintegral_map (K.measurable_coe (measurable_fst hA)) measurable_prodMk_left]

noncomputable def guardedUniformPosition {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ) (q : Vec d) (r : Vec d × ℝ) : Vec d :=
  (guardedReference b n H (q,r.1) (Real.log r.2)).1

theorem guarded_uniform_position_measurable {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ) (hH : Measurable H) (q : Vec d) :
    Measurable (guardedUniformPosition b n H q) := by
  let T := guardedProposal (stableProposal b n) (stableRunDomain b n)
  have hT : Measurable T := (stable_guarded_preserves_volume b n).measurable
  have hz : Measurable (fun r : Vec d × ℝ => (q,r.1)) := measurable_const.prodMk measurable_fst
  have hA : Measurable (fun r : Vec d × ℝ => min 0 (H (q,r.1)-H (T (q,r.1)))) :=
    measurable_const.min ((hH.comp hz).sub (hH.comp (hT.comp hz)))
  have hcond : MeasurableSet {r : Vec d × ℝ | Real.log r.2 ≤ min 0 (H (q,r.1)-H (T (q,r.1)))} :=
    measurableSet_le (Real.measurable_log.comp measurable_snd) hA
  have hbranch : Measurable (fun r : Vec d × ℝ =>
      if Real.log r.2 ≤ min 0 (H (q,r.1)-H (T (q,r.1))) then T (q,r.1) else (q,r.1)) :=
    (hT.comp hz).ite hcond hz
  exact measurable_fst.comp hbranch

noncomputable def guardedPhaseKernel {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ) (hH : Measurable H) (c : ℝ) :
    Kernel (Phase (Vec d)) (Phase (Vec d)) :=
  Continuous.involutiveMH (boltzmannWeight H c) (boltzmann_measurable H hH c)
    (guardedProposal (stableProposal b n) (stableRunDomain b n))
    (guarded_proposal_measurable _ _ (stable_proposal_measurable b n) (stable_run_domain_measurable b n))

theorem guarded_uniform_position_law {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ) (hH : Measurable H)
    (c : ℝ) (hc : 0 < c) (eta : Kernel (Vec d) (Vec d)) [IsMarkovKernel eta] (q : Vec d) :
    ((eta q).prod openUniform).map (guardedUniformPosition b n H q) =
      conditionalPositionKernel eta (guardedPhaseKernel b n H hH c) q := by
  letI := open_uniform_probability
  have hmeas := guarded_uniform_position_measurable b n H hH q
  ext s hs
  rw [Measure.map_apply hmeas hs,Measure.prod_apply (hs.preimage hmeas),guarded_conditional_position_apply _ _ _ _ hs]
  apply lintegral_congr
  intro p
  let f := fun u => guardedReference b n H (q,p) (Real.log u)
  have hf : Measurable f := by
    unfold f guardedReference
    exact measurable_const.ite (measurableSet_le Real.measurable_log measurable_const) measurable_const
  have he := guarded_uniform_phase_law b n H hH c hc (q,p)
  change _ = guardedPhaseKernel b n H hH c (q,p) (Prod.fst ⁻¹' s)
  rw [guardedPhaseKernel,← he,Measure.map_apply hf (hs.preimage measurable_fst)]
  rfl

/-- Exact rotated Gaussian retry law at a fixed position, including
its state-independent successful mass. -/
theorem dense_retry_momentum_law {d k : Nat} (alpha : ℝ) (ha : 0 < alpha)
    (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d)
    (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) (q : Vec d) :
    (successVectorSource d k).map (fun r => (B q).U.mulVec (pairMomentum (diagonalSoftAbsMass alpha ha (lambda q)) r)) =
      (retrySuccess k ^ d) • denseMomentumKernel alpha ha B lambda q := by
  let m := diagonalSoftAbsMass alpha ha (lambda q)
  have hU := (orthogonal_volume (B q)).measurable
  change (successVectorSource d k).map ((B q).U.mulVec ∘ pairMomentum m) = _
  rw [← Measure.map_map hU (pair_momentum_measurable m),success_pair_momentum_law,Measure.map_smul,
    dense_momentum_density,dense_momentum_kernel_apply alpha ha B lambda hB hl q]
  · rfl
  · exact hU.aemeasurable

noncomputable def guardedCappedPosition {d k : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ)
    (B : OrthogonalBasis d) (m : DiagonalMass d) (q : Vec d) (r : RetryStream d k × ℝ) : Vec d := by
  classical
  exact if r.1 ∈ allGaussianSuccess d k then
    guardedUniformPosition b n H q (B.U.mulVec (pairMomentum m r.1),r.2) else q

theorem guarded_capped_position_measurable {d k : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ) (hH : Measurable H)
    (B : OrthogonalBasis d) (m : DiagonalMass d) (q : Vec d) :
    Measurable (guardedCappedPosition (k := k) b n H B m q) := by
  classical
  have hm := (orthogonal_volume B).measurable.comp (pair_momentum_measurable (n := k) m)
  exact ((guarded_uniform_position_measurable b n H hH q).comp ((hm.comp measurable_fst).prodMk measurable_snd)).ite
    ((all_gaussian_success_measurable d k).preimage measurable_fst) measurable_const

/-- Fixed, independent trial budgets give the exact lazy guarded position
kernel. This applies to position-dependent metrics: the success mass is
independent of metric and position, since scaling follows rejection. -/
theorem guarded_capped_position_law {d k : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n : Nat) (H : Phase (Vec d) → ℝ) (hH : Measurable H)
    (c : ℝ) (hc : 0 < c) (alpha : ℝ) (ha : 0 < alpha)
    (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d)
    (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) (q : Vec d) :
    ((retryStreamLaw d k).prod openUniform).map (guardedCappedPosition b n H (B q) (diagonalSoftAbsMass alpha ha (lambda q)) q) =
      lazyKernel (conditionalPositionKernel (denseMomentumKernel alpha ha B lambda) (guardedPhaseKernel b n H hH c)) (retrySuccess k ^ d) q := by
  classical
  letI := open_uniform_probability
  letI : IsProbabilityMeasure (retryStreamLaw d k) := by unfold retryStreamLaw; infer_instance
  letI := dense_momentum_kernel_markov alpha ha B lambda hB hl
  let μ := (retryStreamLaw d k).prod openUniform
  let A : Set (RetryStream d k × ℝ) := Prod.fst ⁻¹' allGaussianSuccess d k
  let m := diagonalSoftAbsMass alpha ha (lambda q)
  let f := guardedCappedPosition (k := k) b n H (B q) m q
  let g := guardedUniformPosition b n H q
  let T : RetryStream d k × ℝ → Vec d × ℝ := Prod.map (fun r => (B q).U.mulVec (pairMomentum m r)) id
  have hA : MeasurableSet A := (all_gaussian_success_measurable d k).preimage measurable_fst
  have hf := guarded_capped_position_measurable (k := k) b n H hH (B q) m q
  have hg := guarded_uniform_position_measurable b n H hH q
  have hm : Measurable (fun r : RetryStream d k => (B q).U.mulVec (pairMomentum m r)) :=
    (orthogonal_volume (B q)).measurable.comp (pair_momentum_measurable (n := k) m)
  have hT : Measurable T := (hm.comp measurable_fst).prodMk measurable_snd
  have he1 : f =ᵐ[μ.restrict A] g ∘ T := by
    filter_upwards [ae_restrict_mem (μ := μ) hA] with r hr
    exact if_pos hr
  have he2 : f =ᵐ[μ.restrict Aᶜ] fun _ => q := by
    filter_upwards [ae_restrict_mem (μ := μ) hA.compl] with r hr
    exact if_neg hr
  have hs : μ.restrict A = (successVectorSource d k).prod openUniform := by
    unfold μ A
    have he : Prod.fst ⁻¹' allGaussianSuccess d k = allGaussianSuccess d k ×ˢ (univ : Set ℝ) := by ext z; simp
    rw [he,← Measure.restrict_prod_eq_prod_univ]
    rfl
  have hAmass : μ A = retrySuccess k ^ d := by
    unfold μ A
    have he : Prod.fst ⁻¹' allGaussianSuccess d k = allGaussianSuccess d k ×ˢ (univ : Set ℝ) := by ext z; simp
    rw [he,Measure.prod_prod,measure_univ,mul_one,all_gaussian_success_mass]
  change μ.map f = _
  have hsplit : μ.map f = (μ.restrict A).map f + (μ.restrict Aᶜ).map f := by
    rw [← Measure.map_add _ _ hf,Measure.restrict_add_restrict_compl hA]
  rw [hsplit,Measure.map_congr he1,Measure.map_congr he2,← Measure.map_map hg hT,hs]
  have hmap : ((successVectorSource d k).prod openUniform).map T =
      ((retrySuccess k ^ d) • denseMomentumKernel alpha ha B lambda q).prod openUniform := by
    unfold T
    rw [← Measure.map_prod_map _ _ hm measurable_id,dense_retry_momentum_law alpha ha B lambda hB hl q,Measure.map_id]
  rw [hmap,Measure.prod_smul_left,Measure.map_smul _ hg.aemeasurable,guarded_uniform_position_law b n H hH c hc,
    Measure.map_const,Measure.restrict_apply_univ,measure_compl hA (measure_ne_top μ _),measure_univ,hAmass]
  rfl

/-- The guarded position kernel remains invariant with capped dense
Gaussian refresh. No condition on global implicit-root uniqueness is used. -/
theorem guarded_capped_dense_invariant {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (n k : Nat) (model : Model d) (hm : Measurable model.logDensity)
    (alpha : ℝ) (ha : 0 < alpha) (B : Vec d → OrthogonalBasis d) (lambda : Vec d → Vec d)
    (hB : ∀ i j, Measurable (fun q => (B q).U i j)) (hl : Measurable lambda) (c : ℝ) (hc : 0 ≤ c)
    [IsProbabilityMeasure (targetLaw model c)] (he : Measurable (energy model (denseSoftAbsOps alpha B lambda))) :
    (lazyKernel (conditionalPositionKernel (denseMomentumKernel alpha ha B lambda)
      (guardedPhaseKernel b n (energy model (denseSoftAbsOps alpha B lambda)) he (c*gaussianPhaseConstant d)))
      (retrySuccess k ^ d)).Invariant (targetLaw model c) :=
  lazy_kernel_invariant _ _ (stable_guarded_dense_position_invariant b n model hm alpha ha B lambda hB hl c hc he)
    _ (retry_success_pow_le_one k d)

/-- Generated momentum, guarded trajectory and original acceptance draw.
Outer none is unresolved, not a Markov self-loop. Genuine exhaustion
holds the original position, independently of numerical branch checks. -/
def guardedGeneratedPositionBox {d : Nat} (p n terms parts fuel : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool) (H : Phase (BoxVec d) → RatInterval)
    (q : BoxVec d) (basis : Fin d → Fin d → RatInterval) (s : BoxVec d)
    (draws : Fin d → List (GaussianDraw RatInterval)) (u : RatInterval) : Option (BoxVec d) := do
  match ← denseMomentumBox p terms parts fuel basis s draws with
  | none => some q
  | some momentum => (guardedBoxWithExclusion p n eps F V Jk Jd c O H (q,momentum) u).map Prod.fst

/-- The executable update refines the exact capped reference whose
probability law was proved above, using precisely the same original
uniforms. -/
theorem guarded_generated_position_sound {d k : Nat} (p n terms parts fuel : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (H : Phase (Vec d) → ℝ) (E : Phase (BoxVec d) → RatInterval) (hE : EnergyOracle H E)
    (q s out : BoxVec d) (x : Vec d) (hq : boxContains q x) (m : DiagonalMass d) (hv : boxContains s (fun i => (m.variance i : ℝ)))
    (B : OrthogonalBasis d) (basis : Fin d → Fin d → RatInterval)
    (hU : ∀ i j, Contains (basis i j).real (B.U i j))
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → Fin k → GaussianDraw ℝ)
    (hr : ∀ i j, ValidGaussianDraw (rs i j)) (hdraws : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (List.ofFn (rs i)))
    (u : RatInterval) (ur : ℝ) (hu : Contains u.real (Real.log ur))
    (ho : guardedGeneratedPositionBox p n terms parts fuel eps F V Jk Jd c O E q basis s bs u = some out) :
    boxContains out (guardedCappedPosition b n H B m x (rawPairs rs,ur)) := by
  classical
  cases hg : denseMomentumBox p terms parts fuel basis s bs with
  | none => simp [guardedGeneratedPositionBox,hg] at ho
  | some res =>
    have he := dense_momentum_box_sound p terms parts fuel basis s B.U _ hU hv bs _ hdraws res hg
    unfold denseGeneratedMomentum at he
    rw [raw_momentum_pair_eq m rs hr] at he
    by_cases h : rawPairs rs ∈ allGaussianSuccess d k
    · rw [if_pos h] at he
      simp only [Option.map_some] at he
      cases he with
      | some hp =>
        rename_i mom
        cases ht : guardedBoxWithExclusion p n eps F V Jk Jd c O E (q,mom) u with
        | none => simp [guardedGeneratedPositionBox,hg,ht] at ho
        | some a =>
          have hEq : a.1 = out := by simpa [guardedGeneratedPositionBox,hg,ht] using ho
          have hs := guarded_box_exclusion_refines p n eps force velocity b F V Jk Jd hF hV c hk hd O hO even odd H E hE
            (q,mom) a (x,B.U.mulVec (pairMomentum m (rawPairs rs))) u (Real.log ur) ⟨hq,hp⟩ hu ht
          rw [← hEq,guardedCappedPosition,if_pos h]
          exact hs.1
    · rw [if_neg h] at he
      cases he
      have hEq : q = out := by simpa [guardedGeneratedPositionBox,hg] using ho
      rw [← hEq,guardedCappedPosition,if_neg h]
      exact hq

end AxiomInfer.RMHMC

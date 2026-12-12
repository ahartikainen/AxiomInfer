import AxiomInferPositionProvider.Density
import AxiomInferPositionProvider.Search
import AxiomInferStableProvider
import AxiomInfer.MCMC.RMHMC.GuardedRefresh

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.Probability MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Classical

/-- The guarded phase transition followed by the position projection;
its conditional refresh is tied to exactly the same model and metric. -/
noncomputable def providerPositionKernel {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) {eps : ℝ}
    (b : StableBranch s.force s.velocity eps) (n : Nat) (c : ℝ) : Kernel (Vec d) (Vec d) :=
  conditionalPositionKernel (providerMomentumKernel s)
    (rmPolicyKernel s b n (provider_energy_measurable s hm) (c*gaussianPhaseConstant d))

theorem provider_position_kernel_invariant {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) {eps : ℝ}
    (b : StableBranch s.force s.velocity eps) (n : Nat) (c : ℝ) (hc : 0 ≤ c)
    [IsProbabilityMeasure (targetLaw model c)] :
    (providerPositionKernel s hm b n c).Invariant (targetLaw model c) := by
  let := provider_momentum_kernel_markov s hm
  unfold providerPositionKernel
  apply conditional_position_invariant
  rw [provider_joint_law s hm c hc]
  exact rm_policy_phase_invariant s b n (provider_energy_measurable s hm) _

/-- A fixed capped tape produces a state-independent mixture of a valid
position move and a hold. This is not a license to hold on arithmetic failure. -/
noncomputable def providerCappedKernel {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) {eps : ℝ}
    (b : StableBranch s.force s.velocity eps) (n k : Nat) (c : ℝ) : Kernel (Vec d) (Vec d) :=
  lazyKernel (providerPositionKernel s hm b n c) (retrySuccess k ^ d)

theorem provider_capped_kernel_invariant {d : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) {eps : ℝ}
    (b : StableBranch s.force s.velocity eps) (n k : Nat) (c : ℝ) (hc : 0 ≤ c)
    [IsProbabilityMeasure (targetLaw model c)] :
    (providerCappedKernel s hm b n k c).Invariant (targetLaw model c) :=
  lazy_kernel_invariant _ _ (provider_position_kernel_invariant s hm b n c hc) _ (retry_success_pow_le_one k d)

/-- The independent standard-normal tape is shared by the mathematical
position law and the certified numerical evaluation. -/
noncomputable def providerPairMomentum {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q : Vec d) (r : RetryStream d k) : Vec d :=
  (providerMomentumFactor s q).mulVec (fun i => firstGaussianValue k (r i))

theorem provider_pair_momentum_measurable {d k : Nat} {model : Model d} (s : SoftAbsProvider model) (q : Vec d) :
    Measurable (providerPairMomentum (k := k) s q) :=
  (provider_momentum_linear_measurable s q).comp
    (Measurable.of_eval fun i => (first_value_measurable k).comp (measurable_pi_apply i))

theorem provider_momentum_success_law {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) (q : Vec d) :
    (successVectorSource d k).map (providerPairMomentum s q) =
      (retrySuccess k ^ d) • providerMomentumKernel s q := by
  have hfirst : Measurable (fun (r : Fin d → Fin k → TrialPair) i => firstGaussianValue k (r i)) :=
    Measurable.of_eval fun i => (first_value_measurable k).comp (measurable_pi_apply i)
  have hf := provider_momentum_linear_measurable s q
  change (successVectorSource d k).map ((providerMomentumFactor s q).mulVec ∘
    (fun (r : Fin d → Fin k → TrialPair) i => firstGaussianValue k (r i))) = _
  rw [← Measure.map_map hf hfirst,joint_gaussian_success_law,Measure.map_smul]
  · rw [provider_momentum_kernel_apply s hm q]
    rfl
  · exact hf.aemeasurable

noncomputable def providerCappedPosition {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    {eps : ℝ} (b : StableBranch s.force s.velocity eps) (n : Nat) (q : Vec d) (r : RetryStream d k × ℝ) : Vec d := by
  classical
  exact if r.1 ∈ allGaussianSuccess d k then
    guardedUniformPosition b n (RMHMC.energy model s.metricOps) q (providerPairMomentum s q r.1,r.2) else q

theorem provider_capped_position_measurable {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) {eps : ℝ}
    (b : StableBranch s.force s.velocity eps) (n : Nat) (q : Vec d) :
    Measurable (providerCappedPosition (k := k) s b n q) := by
  classical
  exact ((guarded_uniform_position_measurable b n _ (provider_energy_measurable s hm) q).comp
    (((provider_pair_momentum_measurable (k := k) s q).comp measurable_fst).prodMk measurable_snd)).ite
    ((all_gaussian_success_measurable d k).preimage measurable_fst) measurable_const

/-- Full pair-source pushforward, including the probability mass of
exhaustion. The reference law is invariant without conditioning on a
numerical solver's success. -/
theorem provider_capped_position_law {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) {eps : ℝ}
    (b : StableBranch s.force s.velocity eps) (n : Nat) (c : ℝ) (hc : 0 < c) (q : Vec d) :
    ((retryStreamLaw d k).prod openUniform).map (providerCappedPosition s b n q) =
      providerCappedKernel s hm b n k c q := by
  classical
  let := open_uniform_probability
  let : IsProbabilityMeasure (retryStreamLaw d k) := by unfold retryStreamLaw; infer_instance
  let := provider_momentum_kernel_markov s hm
  let H := RMHMC.energy model s.metricOps
  have hH := provider_energy_measurable s hm
  have hmass : 0 < c*gaussianPhaseConstant d := by
    apply mul_pos hc
    unfold gaussianPhaseConstant
    exact Finset.prod_pos fun i _ => inv_pos.mpr (Real.sqrt_pos.2 (by positivity))
  let μ := (retryStreamLaw d k).prod openUniform
  let A : Set (RetryStream d k × ℝ) := Prod.fst ⁻¹' allGaussianSuccess d k
  let f := providerCappedPosition (k := k) s b n q
  let g := guardedUniformPosition b n H q
  let T : RetryStream d k × ℝ → Vec d × ℝ := Prod.map (providerPairMomentum s q) id
  have hA : MeasurableSet A := (all_gaussian_success_measurable d k).preimage measurable_fst
  have hf := provider_capped_position_measurable (k := k) s hm b n q
  have hg := guarded_uniform_position_measurable b n H hH q
  have hp := provider_pair_momentum_measurable (k := k) s q
  have hT : Measurable T := (hp.comp measurable_fst).prodMk measurable_snd
  have he1 : f =ᵐ[μ.restrict A] g ∘ T := by
    filter_upwards [ae_restrict_mem (μ := μ) hA] with r hr
    exact ite_eq_left hr
  have he2 : f =ᵐ[μ.restrict Aᶜ] fun _ => q := by
    filter_upwards [ae_restrict_mem (μ := μ) hA.compl] with r hr
    exact ite_eq_right hr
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
      ((retrySuccess k ^ d) • providerMomentumKernel s q).prod openUniform := by
    unfold T
    rw [← Measure.map_prod_map _ _ hp measurable_id,provider_momentum_success_law s hm q,Measure.map_id]
  rw [hmap,Measure.prod_smul_left,Measure.map_smul _ hg.aemeasurable,guarded_uniform_position_law b n H hH _ hmass,
    Measure.map_const,Measure.restrict_apply_univ,measure_compl hA (measure_ne_top μ _),measure_univ,hAmass]
  rfl

/-- Exact pointwise correspondence between the original signed-uniform tape
and the pair source used in the invariant law. -/
theorem provider_raw_momentum_eq {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (q : Vec d) (rs : Fin d → Fin k → GaussianDraw ℝ) (hr : ∀ i j, ValidGaussianDraw (rs i j)) :
    providerGeneratedMomentum s q (fun i => List.ofFn (rs i)) =
      if rawPairs rs ∈ allGaussianSuccess d k then some (providerPairMomentum s q (rawPairs rs)) else none := by
  classical
  let m : DiagonalMass d := ⟨fun _ => 1, fun _ => zero_lt_one⟩
  have he := raw_momentum_pair_eq m rs hr
  change generatedMomentum (fun _ : Fin d => 1) (fun i => List.ofFn (rs i)) = _ at he
  unfold providerGeneratedMomentum
  rw [he]
  by_cases h : rawPairs rs ∈ allGaussianSuccess d k
  · rw [ite_eq_left h,ite_eq_left h]
    have hunit : pairMomentum m (rawPairs rs) = (fun i => firstGaussianValue k (rawPairs rs i)) := by
      funext i
      change Real.sqrt (1 : ℝ) * firstGaussianValue k (rawPairs rs i) = _
      rw [Real.sqrt_one, one_mul]
    rw [hunit]; rfl
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

/-- One complete interval position update. It consumes the same fixed
Gaussian tape and the same original acceptance draw even when retried. -/
def providerPositionBox {d : Nat} (c : RMRootConfig d) (policy : RMUniformPolicy d)
    (kr dr : List ℚ) (iterations n : Nat) (q : BoxVec d)
    (draws : Fin d → List (GaussianDraw RatInterval)) (u : RatInterval) : Option (BoxVec d) := do
  match ← providerMomentumRefreshBox c q draws with
  | none => return q
  | some p => return (← rmUniformPolicyTransition c policy kr dr iterations n (q,p) u).1

/-- Partial soundness from the original tape to the position of the exact
invariant capped transition. Numerical none is not an output sample. -/
theorem provider_position_box_sound {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (c : RMRootConfig d) (hc : c.Valid s) (hm : ∀ q, DifferentiableAt ℝ s.metric q)
    (policy : RMUniformPolicy d) (b : StableBranch s.force s.velocity (policy.eps : ℝ))
    (ha : b.admitted = phaseDomain policy.admission) (hk : b.kickRegion = rootDomain policy.kick.domain)
    (hd : b.driftRegion = rootDomain policy.drift.domain) (kr dr : List ℚ) (iterations n : Nat)
    (qb out : BoxVec d) (q : Vec d) (hq : boxContains qb q)
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → Fin k → GaussianDraw ℝ)
    (hr : ∀ i j, ValidGaussianDraw (rs i j)) (ht : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (List.ofFn (rs i)))
    (u : RatInterval) (r : ℝ) (hu : Contains u.real (Real.log r))
    (ho : providerPositionBox c policy kr dr iterations n qb bs u = some out) :
    boxContains out (providerCappedPosition s b n q (rawPairs rs,r)) := by
  classical
  cases hg : providerMomentumRefreshBox c qb bs with
  | none => simp [providerPositionBox,hg] at ho
  | some res =>
    have he := provider_momentum_refresh_sound s c hc qb q hq bs _ ht res hg
    rw [provider_raw_momentum_eq s q rs hr] at he
    by_cases h : rawPairs rs ∈ allGaussianSuccess d k
    · rw [ite_eq_left h] at he
      cases he with
      | some hp =>
        rename_i mom
        cases hstep : rmUniformPolicyTransition c policy kr dr iterations n (qb,mom) u with
        | none => simp [providerPositionBox,hg,hstep] at ho
        | some a =>
          have heq : a.1 = out := by simpa [providerPositionBox,hg,hstep] using ho
          have hO : BranchDomainOracle b.admitted (classifyPhaseDomain policy.admission) := by
            rw [ha]
            exact classify_phase_domain_sound _
          have hs := rm_policy_transition_sound s c hc hm policy.eps b kr dr iterations n policy.kick.domain policy.drift.domain
            (by rw [hk]) (by rw [hd]) _ hO (qb,mom) a (q,providerPairMomentum s q (rawPairs rs)) ⟨hq,hp⟩ u (Real.log r) hu hstep
          rw [← heq,providerCappedPosition,ite_eq_left h]
          exact hs.1
    · rw [ite_eq_right h] at he
      cases he
      have heq : qb = out := by simpa [providerPositionBox,hg] using ho
      rw [← heq,providerCappedPosition,ite_eq_right h]
      exact hq

/-- Retry arithmetic only. The policy, exact state, Gaussian draws and log
acceptance draw are fixed; each attempt supplies enclosures of those inputs. -/
structure RMPositionAttempt (d : Nat) where
  config : RMRootConfig d
  kickRadii : List ℚ
  driftRadii : List ℚ
  iterations : Nat
  position : BoxVec d
  draws : Fin d → List (GaussianDraw RatInterval)
  logUniform : RatInterval

def RMPositionAttempt.run {d : Nat} (a : RMPositionAttempt d) (policy : RMUniformPolicy d) (n : Nat) : Option (BoxVec d) :=
  providerPositionBox a.config policy a.kickRadii a.driftRadii a.iterations n a.position a.draws a.logUniform

def providerPositionSearch {d : Nat} (policy : RMUniformPolicy d) (n : Nat)
    (attempt : Nat → RMPositionAttempt d) (precisions : List Nat) : Option (Nat × BoxVec d) :=
  positionPrecisionSearch (fun p => (attempt p).run policy n) precisions

theorem provider_position_search_sound {d k : Nat} {model : Model d} (s : SoftAbsProvider model)
    (hm : ∀ q, DifferentiableAt ℝ s.metric q) (policy : RMUniformPolicy d)
    (b : StableBranch s.force s.velocity (policy.eps : ℝ))
    (ha : b.admitted = phaseDomain policy.admission) (hk : b.kickRegion = rootDomain policy.kick.domain)
    (hd : b.driftRegion = rootDomain policy.drift.domain) (n : Nat) (q : Vec d)
    (rs : Fin d → Fin k → GaussianDraw ℝ) (hr : ∀ i j, ValidGaussianDraw (rs i j)) (r : ℝ)
    (attempt : Nat → RMPositionAttempt d) (precisions : List Nat)
    (hv : ∀ p, (attempt p).config.Valid s)
    (hq : ∀ p, boxContains (attempt p).position q)
    (ht : ∀ p i, List.Forall₂ GaussianDrawContains ((attempt p).draws i) (List.ofFn (rs i)))
    (hu : ∀ p, Contains (attempt p).logUniform.real (Real.log r))
    (p : Nat) (out : BoxVec d) (ho : providerPositionSearch policy n attempt precisions = some (p,out)) :
    boxContains out (providerCappedPosition s b n q (rawPairs rs,r)) := by
  obtain ⟨_,hs⟩ := position_precision_search_selected _ _ _ _ ho
  exact provider_position_box_sound s (attempt p).config (hv p) hm policy b ha hk hd
    (attempt p).kickRadii (attempt p).driftRadii (attempt p).iterations n (attempt p).position out q (hq p)
    (attempt p).draws rs hr (ht p) (attempt p).logUniform r (hu p) hs

end AxiomInfer.Provider

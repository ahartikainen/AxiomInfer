import AxIRootProvider.Plan

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC AxiomInfer.Numerics

/-- A successful search preserves the full semantic plan certificate,
not just the existence of a root inside the returned enclosure. -/
theorem search_automatic_root_certificate {d : Nat} (F : Vec d → Vec d)
    (D : Vec d → Vec d →L[ℝ] Vec d) (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval))
    (hB : ImageOracle F B) (hJ : JacobianOracle D J) (hd : ∀ x, HasFDerivAt F (D x) x)
    (iterations : Nat) (seed : BoxVec d) (radii : List ℚ) (p : RootPlan d) (out : BoxVec d)
    (h : searchAutomaticRoot B J iterations seed radii = some (p,out)) :
    p.Valid F ∧ localContractCheck p.domain p.image p.jacobian p.contraction = true := by
  induction radii with
  | nil => simp [searchAutomaticRoot] at h
  | cons radius rest ih =>
    by_cases hn : radius < 0
    · exact ih (by simpa [searchAutomaticRoot,hn] using h)
    · cases hc : tryAutomaticRoot B J iterations (expandRootDomain seed radius) with
      | none => exact ih (by simpa [searchAutomaticRoot,hn,hc] using h)
      | some result =>
        have he : result = (p,out) := Option.some.inj (by simpa [searchAutomaticRoot,hn,hc] using h)
        have hr : tryAutomaticRoot B J iterations (expandRootDomain seed radius) = some (p,out) := he ▸ hc
        unfold tryAutomaticRoot at hr
        cases hp : makeAutomaticPlan B J iterations (expandRootDomain seed radius) with
        | none => simp [hp] at hr
        | some plan =>
          cases ho : runRootPlan plan B with
          | none => simp [hp,ho] at hr
          | some b =>
            simp [hp,ho] at hr
            exact hr.1 ▸ make_automatic_plan_sound F D B J hB hJ hd iterations _ plan hp

/-- Full uniqueness in the checked domain, including fixed points not
already known to lie inside the narrowed Picard enclosure. -/
theorem checked_root_plan_unique {d : Nat} (p : RootPlan d) (F : Vec d → Vec d)
    (hv : p.Valid F) (hc : localContractCheck p.domain p.image p.jacobian p.contraction = true) :
    ∀ a ∈ rootDomain p.domain, ∀ b ∈ rootDomain p.domain, F a = a → F b = b → a = b := by
  obtain ⟨D,hi,hd,hj⟩ := hv
  exact local_unique_from_certificate _ _ _ _ F D hc hi hd hj

/-- The reverse drift certificate initially concerns the *reverse*
selected momentum. First identify that momentum using the reverse kick
certificate, then transport the drift certificate. This avoids assuming
that the forward and reverse solvers selected the same branch. -/
theorem automatic_reverse_pair_sound {d : Nat} {force velocity : Vec d → Vec d → Vec d}
    {eps : ℝ} {z : Phase (Vec d)} (s : LocalStep force velocity eps z)
    (t : LocalStep force velocity (-eps) s.output)
    (half original : BoxVec d) (kp dp : RootPlan d)
    (hh : boxContains half s.half) (hq : boxContains original z.1)
    (htk : t.half ∈ rootDomain kp.domain) (htd : t.position ∈ rootDomain dp.domain)
    (hk : kp.Valid (kickMap force (-eps) s.output.1 s.output.2))
    (hd : dp.Valid (driftMap velocity (-eps) s.output.1 t.half))
    (h : reverseDomainCheck half original kp dp = true) :
    t.half = s.half ∧ t.position = z.1 ∧ t.output = z := by
  have hr := Bool.and_eq_true_iff.mp h
  have hr2 := Bool.and_eq_true_iff.mp hr.1
  have hr3 := Bool.and_eq_true_iff.mp hr2.1
  have hk1 := box_subset_sound half kp.domain s.half hr3.1 hh
  have hd1 := box_subset_sound original dp.domain z.1 hr3.2 hq
  have he := checked_root_plan_unique kp _ hk hr2.2 t.half htk s.half hk1 t.kick (reverse_kick_fixed s)
  have hv : dp.Valid (driftMap velocity (-eps) s.position s.half) := by
    simpa only [LocalStep.output,he] using hd
  have hp := checked_root_plan_unique dp _ hv hr.2 t.position htd z.1 hd1
    (by simpa only [LocalStep.output,he] using t.drift) (reverse_drift_fixed s)
  exact ⟨he,hp,reverse_domain_check_sound s t half original kp dp hh hq htk htd hk hv h⟩

end AxiomInfer.Provider

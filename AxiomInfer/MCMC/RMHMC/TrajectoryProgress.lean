import AxiomInfer.MCMC.RMHMC.TransitionResolution
import AxiomInfer.MCMC.RMHMC.BranchResolution

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Same fixed branch across precisions. The root/force oracles are
allowed to improve, but the exact reference domain is not changed. -/
def GuardedAttempt.probe {d : Nat} (a : GuardedAttempt d) (p n : Nat) (eps : ℚ) : Option (Option (Phase (BoxVec d))) :=
  guardedProposalBox p n eps a.forceBox a.velocityBox a.kickJacobian a.driftJacobian a.plan a.domain a.initial

/-- Conditional progress of the actual reversible step. In addition to
soundness, the forward implicit solve must produce tightening enclosures,
and the reverse roots must be strictly inside their fixed regions. -/
theorem reversible_step_eventually {d : Nat} (attempt : Nat → GuardedAttempt d) (eps : ℚ)
    (a out : Nat → Phase (BoxVec d)) (r : Nat → BoxVec d) (root pos : Vec d)
    (kick drift : BoxVec d) (hk : ∀ p, (attempt p).plan.kick.domain = kick)
    (hd : ∀ p, (attempt p).plan.drift.domain = drift)
    (hr : TighteningBox r root) (hq : TighteningBox (fun p => (a p).1) pos)
    (hki : ∀ i, ((kick i).lo : ℝ) < -root i ∧ -root i < (kick i).hi)
    (hdi : ∀ i, ((drift i).lo : ℝ) < pos i ∧ pos i < (drift i).hi)
    (ha : ∀ᶠ p in atTop, (attempt p).domain (a p) = some true)
    (hrev : ∀ᶠ p in atTop, (attempt p).domain (boxFlip (out p)) = some true)
    (hs : ∀ᶠ p in atTop, fixedBranchStep p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (a p) = some (r p,out p)) :
    ∀ᶠ p in atTop, reversibleBoxStep p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain (a p) = some (out p) := by
  filter_upwards [ha,hrev,hs,reverse_domain_inclusion_eventually kick drift r (fun p => (a p).1) root pos hr hq hki hdi] with p ha hrev hs hsub
  simp [reversibleBoxStep,ha,hs,hrev,hk p,hd p,hsub.1,hsub.2]

/-- Finite trajectory composition of the actual certified local solves.
Each precision attempt retains the same mathematical branch plan. -/
theorem reversible_run_eventually {d : Nat} (attempt : Nat → GuardedAttempt d) (eps : ℚ)
    (trace : Nat → Nat → Phase (BoxVec d)) (n : Nat)
    (hzero : ∀ p, trace p 0 = (attempt p).initial)
    (hstep : ∀ k < n, ∀ᶠ p in atTop, reversibleBoxStep p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain (trace p k) = some (trace p (k+1))) :
    ∀ᶠ p in atTop, reversibleBoxRun p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain n (attempt p).initial = some (trace p n) := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun p => by simp [reversibleBoxRun,hzero p])
  | succ n ih =>
    filter_upwards [ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk)),hstep n (Nat.lt_succ_self n)] with p hp hs
    simp [reversibleBoxRun,hp,hs]

theorem guarded_probe_admitted_eventually {d : Nat} (attempt : Nat → GuardedAttempt d) (eps : ℚ)
    (trace : Nat → Nat → Phase (BoxVec d)) (n : Nat)
    (hzero : ∀ p, trace p 0 = (attempt p).initial)
    (hstep : ∀ k < n, ∀ᶠ p in atTop, reversibleBoxStep p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain (trace p k) = some (trace p (k+1))) :
    ∀ᶠ p in atTop, (attempt p).probe p n eps = some (some (boxFlip (trace p n))) := by
  filter_upwards [reversible_run_eventually attempt eps trace n hzero hstep] with p hp
  simp [GuardedAttempt.probe,guardedProposalBox,hp]

/-- If the exclusion certificate succeeds, soundness rules out a
contradictory successful reversible run. This turns the two paths into
one consistent proposal classifier. -/
theorem guarded_probe_excluded {d : Nat} (n p : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (H : Phase (Vec d) → ℝ) (z : Phase (Vec d)) (u : ℝ)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (a : GuardedAttempt d) (ha : a.Sound b H z u)
    (hx : guardExclusion p n eps a.forceBox a.velocityBox a.kickJacobian a.driftJacobian a.plan a.domain a.initial = true) :
    a.probe p n eps = some none := by
  obtain ⟨hF,hV,hk,hd,hO,_,hin,_⟩ := ha
  have hn := guard_exclusion_sound p n eps force velocity b a.forceBox a.velocityBox a.kickJacobian a.driftJacobian
    hF hV a.plan hk hd a.domain hO a.initial z hin hx
  cases hr : reversibleBoxRun p eps a.forceBox a.velocityBox a.kickJacobian a.driftJacobian a.plan a.domain n a.initial with
  | none => simp [GuardedAttempt.probe,guardedProposalBox,hr,hx]
  | some run =>
    have hp : guardedProposalBox p n eps a.forceBox a.velocityBox a.kickJacobian a.driftJacobian a.plan a.domain a.initial = some (some (boxFlip run)) := by
      simp [guardedProposalBox,hr]
    have hs := guarded_proposal_box_sound p n eps force velocity b a.forceBox a.velocityBox a.kickJacobian a.driftJacobian
      hF hV a.plan hk hd a.domain hO even odd a.initial z hin _ hp
    exact False.elim (hn hs.1)

/-- A certified forward domain exit suffices for eventual exclusion.
No iteration failure or approximate return equality is used. -/
theorem guard_exclusion_forward_eventually {d : Nat} (attempt : Nat → GuardedAttempt d) (eps : ℚ) (n : Nat)
    (h : ∀ᶠ p in atTop, forwardDomainProbe p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain n (attempt p).initial = some .outside) :
    ∀ᶠ p in atTop, guardExclusion p n eps (attempt p).forceBox (attempt p).velocityBox (attempt p).kickJacobian
      (attempt p).driftJacobian (attempt p).plan (attempt p).domain (attempt p).initial = true := by
  filter_upwards [h] with p hp
  simp [guardExclusion,hp]

/-- A finite precision search over the complete proposal and acceptance
arithmetic. The only dependence on the acceptance draw is its log
uniform enclosure; proposal computation cannot inspect that draw. -/
def withAcceptanceDraw {d : Nat} (a : GuardedAttempt d) (u : RatInterval) : GuardedAttempt d :=
  {a with logUniform := u}

theorem complete_guarded_precision_ae {d : Nat} (n : Nat) (eps : ℚ) (attempt : Nat → GuardedAttempt d)
    (candidate : Nat → Phase (BoxVec d)) (u : ℝ → Nat → RatInterval) (y z : ℝ)
    (hprobe : (∀ᶠ p in atTop, (attempt p).probe p n eps = some none) ∨
      (∀ᶠ p in atTop, (attempt p).probe p n eps = some (some (candidate p))))
    (hu : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), TighteningScalar (u r) (Real.log r))
    (ha : TighteningScalar (fun p => (attempt p).energy (attempt p).initial) y)
    (hb : TighteningScalar (fun p => (attempt p).energy (candidate p)) z) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), ∃ k p out,
      ratGuardedSearch n eps (fun p => withAcceptanceDraw (attempt p) (u r p)) (List.range (k+1)) = some (p,out) := by
  exact rat_guarded_precision_ae (fun p => (attempt p).energy) (fun p => (attempt p).initial) candidate u
    (fun p => (attempt p).probe p n eps) y z hprobe hu ha hb

/-- Reverse-domain failure is an independent valid exclusion witness. -/
theorem guard_exclusion_reverse_eventually {d : Nat} (attempt : Nat → GuardedAttempt d)
    (eps : ℚ) (n : Nat) (trace : Nat → Phase (BoxVec d))
    (hforward : ∀ᶠ p in atTop, forwardDomainProbe p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain n (attempt p).initial = some (.inside (trace p)))
    (hreverse : ∀ᶠ p in atTop, forwardDomainProbe p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain n (boxFlip (trace p)) = some .outside) :
    ∀ᶠ p in atTop, guardExclusion p n eps (attempt p).forceBox (attempt p).velocityBox (attempt p).kickJacobian
      (attempt p).driftJacobian (attempt p).plan (attempt p).domain (attempt p).initial = true := by
  filter_upwards [hforward,hreverse] with p hf hr
  simp [guardExclusion,hf,hr]

/-- Tightening disjoint phase enclosures certify a nonreturning round
trip whenever the two exact phase points differ. -/
theorem phase_separated_eventually {d : Nat} (a b : Nat → Phase (BoxVec d)) (x y : Phase (Vec d))
    (haq : TighteningBox (fun p => (a p).1) x.1) (hap : TighteningBox (fun p => (a p).2) x.2)
    (hbq : TighteningBox (fun p => (b p).1) y.1) (hbp : TighteningBox (fun p => (b p).2) y.2)
    (hxy : x ≠ y) : ∀ᶠ p in atTop, phaseSeparated (a p) (b p) = true := by
  by_cases hq : x.1 = y.1
  · have hp : x.2 ≠ y.2 := fun h => hxy (Prod.ext hq h)
    filter_upwards [box_separated_eventually _ _ _ _ hap hbp hp] with p h
    simp [phaseSeparated,h]
  · filter_upwards [box_separated_eventually _ _ _ _ haq hbq hq] with p h
    simp [phaseSeparated,h]

theorem guard_exclusion_nonreturn_eventually {d : Nat} (attempt : Nat → GuardedAttempt d)
    (eps : ℚ) (n : Nat) (trace back : Nat → Phase (BoxVec d))
    (hforward : ∀ᶠ p in atTop, forwardDomainProbe p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain n (attempt p).initial = some (.inside (trace p)))
    (hreverse : ∀ᶠ p in atTop, forwardDomainProbe p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain n (boxFlip (trace p)) = some (.inside (back p)))
    (hsep : ∀ᶠ p in atTop, phaseSeparated (attempt p).initial (boxFlip (back p)) = true) :
    ∀ᶠ p in atTop, guardExclusion p n eps (attempt p).forceBox (attempt p).velocityBox (attempt p).kickJacobian
      (attempt p).driftJacobian (attempt p).plan (attempt p).domain (attempt p).initial = true := by
  filter_upwards [hforward,hreverse,hsep] with p hf hr hs
  simp [guardExclusion,hf,hr,hs]

/-- Exclusion does not need tightening energy or uniform enclosures. -/
theorem complete_guarded_excluded_finite {d : Nat} (n : Nat) (eps : ℚ) (attempt : Nat → GuardedAttempt d)
    (h : ∀ᶠ p in atTop, (attempt p).probe p n eps = some none) :
    ∃ k p out, ratGuardedSearch n eps attempt (List.range (k+1)) = some (p,out) := by
  apply guarded_precision_search_finite
  filter_upwards [h] with p hp
  change (ratGuardedFinish (attempt p).energy (attempt p).initial (attempt p).logUniform ((attempt p).probe p n eps)).isSome = true
  simp [ratGuardedFinish,hp]

/-- Complete fixed-length admission, numerical resolution and same-draw
refinement, under the explicit local-success and tightening assumptions.
The returned phase is an enclosure, not a rounded exact-law sample. -/
theorem complete_guarded_admitted_refines_ae {d : Nat} (n : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (H : Phase (Vec d) → ℝ) (z : Phase (Vec d))
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (attempt : Nat → GuardedAttempt d) (trace : Nat → Nat → Phase (BoxVec d)) (u : ℝ → Nat → RatInterval)
    (hzero : ∀ p, trace p 0 = (attempt p).initial)
    (hstep : ∀ k < n, ∀ᶠ p in atTop, reversibleBoxStep p eps (attempt p).forceBox (attempt p).velocityBox
      (attempt p).kickJacobian (attempt p).driftJacobian (attempt p).plan (attempt p).domain (trace p k) = some (trace p (k+1)))
    (hu : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), TighteningScalar (u r) (Real.log r))
    (ha : TighteningScalar (fun p => (attempt p).energy (attempt p).initial) (H z))
    (hb : TighteningScalar (fun p => (attempt p).energy (boxFlip (trace p n))) (H (stableProposal b n z)))
    (hsound : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), ∀ p,
      (withAcceptanceDraw (attempt p) (u r p)).Sound b H z (Real.log r)) :
    ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 1)), ∃ k p out,
      ratGuardedSearch n eps (fun p => withAcceptanceDraw (attempt p) (u r p)) (List.range (k+1)) = some (p,out) ∧
      phaseContains out (guardedReference b n H z (Real.log r)) := by
  have h := complete_guarded_precision_ae n eps attempt (fun p => boxFlip (trace p n)) u (H z) (H (stableProposal b n z))
    (Or.inr (guarded_probe_admitted_eventually attempt eps trace n hzero hstep)) hu ha hb
  filter_upwards [h,hsound] with r hr hs
  obtain ⟨k,p,out,ho⟩ := hr
  exact ⟨k,p,out,ho,rat_guarded_search_sound n eps force velocity b H z (Real.log r) even odd _ _ (fun j _ => hs j) p out ho⟩

end AxiomInfer.RMHMC

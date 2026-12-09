import AxiomInfer.MCMC.RMHMC.GuardedRun

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

inductive DomainProbe (d : Nat)
  | outside
  | inside (phase : Phase (BoxVec d))

/-- A separate fallback can establish mathematical exclusion even when
an intermediate forward or reverse state leaves the branch domain.
Solver failure itself is not evidence of exclusion. -/
def forwardDomainProbe {d : Nat} (p : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool) : Nat → Phase (BoxVec d) → Option (DomainProbe d)
  | 0,a => some (.inside a)
  | n+1,a => do
    match ← forwardDomainProbe p eps F V Jk Jd c O n a with
    | .outside => some .outside
    | .inside prev =>
      if ← O prev then (fixedBranchStep p eps F V Jk Jd c prev).map (fun r => .inside r.2) else some .outside

theorem forward_domain_probe_sound {d : Nat} (p : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (n : Nat) (a : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (out : DomainProbe d) (ho : forwardDomainProbe p eps F V Jk Jd c O n a = some out) :
    match out with
    | .outside => z ∉ stableRunDomain b n
    | .inside x => z ∈ stableRunDomain b n ∧ phaseContains x (stableRun b n z) := by
  induction n generalizing out with
  | zero =>
    have he : DomainProbe.inside a = out := Option.some.inj ho
    subst out
    exact ⟨Set.mem_univ _,ha⟩
  | succ n ih =>
    cases hp : forwardDomainProbe p eps F V Jk Jd c O n a with
    | none => simp [forwardDomainProbe,hp] at ho
    | some prev =>
      have hprev := ih prev hp
      cases prev with
      | outside =>
        have he : DomainProbe.outside = out := by simpa [forwardDomainProbe,hp] using ho
        subst out
        exact fun h => hprev h.1
      | inside x =>
        cases hc : O x with
        | none => simp [forwardDomainProbe,hp,hc] at ho
        | some flag =>
          cases flag with
          | false =>
            have he : DomainProbe.outside = out := by simpa [forwardDomainProbe,hp,hc] using ho
            subst out
            exact fun h => Bool.false_ne_true ((hO x _ false hprev.2 hc).mpr h.2)
          | true =>
            have hz := (hO x _ true hprev.2 hc).mp rfl
            cases hs : fixedBranchStep p eps F V Jk Jd c x with
            | none => simp [forwardDomainProbe,hp,hc,hs] at ho
            | some r =>
              have he : DomainProbe.inside r.2 = out := by simpa [forwardDomainProbe,hp,hc,hs] using ho
              subst out
              exact ⟨⟨hprev.1,hz⟩,(fixed_branch_step_sound p eps force velocity b F V Jk Jd hF hV c hk hd x _ hprev.2 hz r hs).2⟩

/-- Disjoint interval enclosures prove different real phase points. -/
def boxesSeparated {d : Nat} (a b : BoxVec d) : Bool :=
  decide (∃ i, (a i).hi < (b i).lo ∨ (b i).hi < (a i).lo)

theorem boxes_separated_ne {d : Nat} (a b : BoxVec d) (x y : Vec d) (ha : boxContains a x) (hb : boxContains b y)
    (h : boxesSeparated a b = true) : x ≠ y := by
  obtain ⟨i,hi⟩ := of_decide_eq_true h
  intro he
  rw [← he] at hb
  rcases hi with hlt | hlt
  · have hh : ((a i).hi : ℝ) < (b i).lo := by exact_mod_cast hlt
    exact (not_lt_of_ge ((hb i).1.trans (ha i).2)) hh
  · have hh : ((b i).hi : ℝ) < (a i).lo := by exact_mod_cast hlt
    exact (not_lt_of_ge ((ha i).1.trans (hb i).2)) hh

def phaseSeparated {d : Nat} (a b : Phase (BoxVec d)) : Bool := boxesSeparated a.1 b.1 || boxesSeparated a.2 b.2

theorem phase_separated_ne {d : Nat} (a b : Phase (BoxVec d)) (x y : Phase (Vec d))
    (ha : phaseContains a x) (hb : phaseContains b y) (h : phaseSeparated a b = true) : x ≠ y := by
  intro he
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact boxes_separated_ne _ _ _ _ ha.1 hb.1 h (congrArg Prod.fst he)
  · exact boxes_separated_ne _ _ _ _ ha.2 hb.2 h (congrArg Prod.snd he)

/-- A false result means no proof of exclusion was found, not admission.
Forward/reverse domain failure is valid only when explicitly classified;
strict interval separation certifies a non-returning round trip. -/
def guardExclusion {d : Nat} (p n : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool) (a : Phase (BoxVec d)) : Bool :=
  match forwardDomainProbe p eps F V Jk Jd c O n a with
  | none => false
  | some .outside => true
  | some (.inside x) =>
    match forwardDomainProbe p eps F V Jk Jd c O n (boxFlip x) with
    | none => false
    | some .outside => true
    | some (.inside y) => phaseSeparated a (boxFlip y)

theorem guard_exclusion_sound {d : Nat} (p n : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (a : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (ho : guardExclusion p n eps F V Jk Jd c O a = true) :
    z ∉ roundTripDomain (stableProposal b n) (stableRunDomain b n) := by
  cases hp : forwardDomainProbe p eps F V Jk Jd c O n a with
  | none => simp [guardExclusion,hp] at ho
  | some prev =>
    have hs := forward_domain_probe_sound p eps force velocity b F V Jk Jd hF hV c hk hd O hO n a z ha prev hp
    cases prev with
    | outside => exact fun hz => hs hz.1
    | inside x =>
      cases hr : forwardDomainProbe p eps F V Jk Jd c O n (boxFlip x) with
      | none => simp [guardExclusion,hp,hr] at ho
      | some rev =>
        have hRev := forward_domain_probe_sound p eps force velocity b F V Jk Jd hF hV c hk hd O hO n (boxFlip x) _ (box_flip_sound _ _ hs.2) rev hr
        cases rev with
        | outside => exact fun hz => hRev hz.2.1
        | inside y =>
          have hsep : phaseSeparated a (boxFlip y) = true := by simpa [guardExclusion,hp,hr] using ho
          have hne := phase_separated_ne _ _ z _ ha (box_flip_sound _ _ hRev.2) hsep
          exact fun hz => hne hz.2.2.symm

/-- Fast positive certificate first; explicit exclusion fallback only
when needed. Still partial: neither an ambiguous equality nor a failed
solver may force a holding transition. -/
def guardedBoxWithExclusion {d : Nat} (p n : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool)
    (H : Phase (BoxVec d) → RatInterval) (a : Phase (BoxVec d)) (u : RatInterval) : Option (Phase (BoxVec d)) :=
  match guardedBoxTransition p n eps F V Jk Jd c O H a u with
  | some x => some x
  | none => if guardExclusion p n eps F V Jk Jd c O a then some a else none

theorem guarded_box_exclusion_refines {d : Nat} (p n : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (H : Phase (Vec d) → ℝ) (E : Phase (BoxVec d) → RatInterval) (hE : EnergyOracle H E)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (u : RatInterval) (ur : ℝ)
    (ha : phaseContains a z) (hu : Contains u.real ur) (ho : guardedBoxWithExclusion p n eps F V Jk Jd c O E a u = some out) :
    phaseContains out (guardedReference b n H z ur) := by
  cases h : guardedBoxTransition p n eps F V Jk Jd c O E a u with
  | some x =>
    have he : x = out := by simpa [guardedBoxWithExclusion,h] using ho
    subst out
    exact guarded_box_transition_sound p n eps force velocity b F V Jk Jd hF hV c hk hd O hO even odd H E hE a x z u ur ha hu h
  | none =>
    by_cases hEx : guardExclusion p n eps F V Jk Jd c O a = true
    · have he : a = out := by simpa [guardedBoxWithExclusion,h,hEx] using ho
      subst out
      have hn := guard_exclusion_sound p n eps force velocity b F V Jk Jd hF hV c hk hd O hO a z ha hEx
      unfold guardedReference
      rw [guarded_proposal_not_mem _ _ hn]
      simpa using ha
    · simp [guardedBoxWithExclusion,h,hEx] at ho

end AxiomInfer.RMHMC

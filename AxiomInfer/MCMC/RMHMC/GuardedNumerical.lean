import AxiomInfer.MCMC.RMHMC.StableBranch
import AxiomInfer.MCMC.RMHMC.AutomaticRoot

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics

/-- The domain is fixed by the mathematical branch policy. Changing the
iteration or precision budget cannot select a different local root. -/
def fixedRoot {d : Nat} (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (c : RootCandidate d) : Option (BoxVec d) := do
  let image ← B c.domain
  let jac ← J c.domain
  certifiedPicard c.domain image jac c.contraction B c.iterations

theorem fixed_root_encloses {d : Nat} (F : Vec d → Vec d) (B : BoxVec d → Option (BoxVec d))
    (J : BoxVec d → Option (Fin d → Fin d → RatInterval)) (c : RootCandidate d)
    (hB : ImageOracle F B) (x : Vec d) (hx : x ∈ rootDomain c.domain) (hf : F x = x)
    (out : BoxVec d) (ho : fixedRoot B J c = some out) : boxContains out x := by
  cases hi : B c.domain with
  | none => simp [fixedRoot,hi] at ho
  | some image =>
    cases hj : J c.domain with
    | none => simp [fixedRoot,hi,hj] at ho
    | some jac =>
      by_cases hc : localContractCheck c.domain image jac c.contraction = true
      · have hb : picardBox B c.iterations c.domain = some out := by
          simpa [fixedRoot,hi,hj,certifiedPicard,hc] using ho
        exact picard_box_sound F B hB x hf _ _ _ ((root_domain_mem _ _).mp hx) hb
      · simp [fixedRoot,hi,hj,certifiedPicard,hc] at ho

structure FixedBranchPlan (d : Nat) where
  kick : RootCandidate d
  drift : RootCandidate d

abbrev BoxJacobian (d : Nat) := BoxVec d → BoxVec d → BoxVec d → Option (Fin d → Fin d → RatInterval)

def fixedBranchStep {d : Nat} (p : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (a : Phase (BoxVec d)) : Option (BoxVec d × Phase (BoxVec d)) := do
  let r ← fixedRoot (boxKickMap p eps F a.1 a.2) (Jk a.1 a.2) c.kick
  let q ← fixedRoot (boxDriftMap p eps V a.1 r) (Jd a.1 r) c.drift
  let f ← F q r
  return (r,(q,boxAdd p r (boxScale (fun _ => -(eps/2)) f)))

/-- Successful execution encloses the same selected local branch, not
merely some unspecified root of the implicit equations. -/
theorem fixed_branch_step_sound {d : Nat} (p : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (a : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z) (hz : z ∈ b.admitted)
    (out : BoxVec d × Phase (BoxVec d)) (ho : fixedBranchStep p eps F V Jk Jd c a = some out) :
    boxContains out.1 (b.half z) ∧ phaseContains out.2 (b.step z) := by
  unfold fixedBranchStep at ho
  cases hr : fixedRoot (boxKickMap p eps F a.1 a.2) (Jk a.1 a.2) c.kick with
  | none => simp [hr] at ho
  | some r =>
    have hkr : b.half z ∈ rootDomain c.kick.domain := hk ▸ interior_subset (b.kickInterior z hz)
    have hrb := fixed_root_encloses (kickMap force (eps : ℝ) z.1 z.2) _ _ _
      (fun x y u hx hy => box_kick_map_sound p eps force F hF a.1 a.2 x y z.1 z.2 u ha.1 ha.2 hx hy)
      (b.half z) hkr (b.kick z hz) r hr
    cases hq : fixedRoot (boxDriftMap p eps V a.1 r) (Jd a.1 r) c.drift with
    | none => simp [hr,hq] at ho
    | some q =>
      have hdr : b.position z ∈ rootDomain c.drift.domain := hd ▸ interior_subset (b.driftInterior z hz)
      have hqb := fixed_root_encloses (driftMap velocity (eps : ℝ) z.1 (b.half z)) _ _ _
        (fun x y u hx hy => box_drift_map_sound p eps velocity V hV a.1 r x y z.1 (b.half z) u ha.1 hrb hx hy)
        (b.position z) hdr (b.drift z hz) q hq
      cases hf : F q r with
      | none => simp [hr,hq,hf] at ho
      | some f =>
        have hfb := hF q r _ _ f hqb hrb hf
        simp [hr,hq,hf] at ho
        rw [← ho,stable_branch_step_on b hz]
        refine ⟨hrb,hqb,?_⟩
        have hs := box_scale_sound (fun _ : Fin d => -(eps/2)) f _ hfb
        have hadd := box_add_sound p _ _ _ _ hrb hs
        intro i
        convert hadd i using 1
        simp only [StableBranch.rawStep,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
        ring

/-- Reverse consistency from actual implicit equations. The same chosen
branch at the momentum-flipped endpoint must contain the old roots.
This is an exact equality theorem, not a comparison of approximate points. -/
theorem stable_step_round_trip {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ}
    (b : StableBranch force velocity eps) (z : Phase (Vec d)) (hz : z ∈ b.admitted)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (hr : HMC.flip (b.step z) ∈ b.admitted)
    (hk : -b.half z ∈ b.kickRegion) (hd : z.1 ∈ b.driftRegion) :
    b.step (HMC.flip (b.step z)) = HMC.flip z := by
  let y := HMC.flip (b.step z)
  have hy : y ∈ b.admitted := hr
  have hy1 : y.1 = b.position z := by simp [y,stable_branch_step_on b hz,StableBranch.rawStep,HMC.flip]
  have hy2 : y.2 = -b.half z + (eps/2) • force (b.position z) (b.half z) := by
    simp [y,stable_branch_step_on b hz,StableBranch.rawStep,HMC.flip,neg_sub,sub_eq_add_neg,add_comm]
  have hkr : kickMap force eps y.1 y.2 (-b.half z) = -b.half z := by
    funext i
    simp [kickMap,hy1,hy2,even,Pi.smul_apply,smul_eq_mul]
  have hh : b.half y = -b.half z := b.kickUnique y hy _ (interior_subset (b.kickInterior y hy)) _ hk (b.kick y hy) hkr
  have hqr : driftMap velocity eps y.1 (b.half y) z.1 = z.1 := by
    funext i
    have he := congrFun (b.drift z hz) i
    simp [driftMap] at he
    simp [driftMap,hy1,hh,odd]
    linarith
  have hq : b.position y = z.1 := b.driftUnique y hy _ (interior_subset (b.driftInterior y hy)) _ hd (b.drift y hy) hqr
  rw [stable_branch_step_on b hy]
  apply Prod.ext
  · exact hq
  · funext i
    have he := congrFun (b.kick z hz) i
    simp [kickMap] at he
    simp [StableBranch.rawStep,hq,hh,even,HMC.flip,Pi.smul_apply,smul_eq_mul]
    linarith

/-- Classifying a represented input as outside the mathematical domain
is distinct from a numerical solver reporting failure. -/
def BranchDomainOracle {d : Nat} (A : Set (Phase (Vec d)))
    (O : Phase (BoxVec d) → Option Bool) : Prop :=
  ∀ a z flag, phaseContains a z → O a = some flag → (flag = true ↔ z ∈ A)

def reversibleBoxStep {d : Nat} (p : Nat) (eps : ℚ)
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (c : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool) (a : Phase (BoxVec d)) : Option (Phase (BoxVec d)) := do
  let ok ← O a
  if !ok then none else do
    let (r,out) ← fixedBranchStep p eps F V Jk Jd c a
    let rev ← O (boxFlip out)
    if rev && boxSubset (fun i => (r i).neg) c.kick.domain && boxSubset a.1 c.drift.domain then some out else none

theorem reversible_box_step_sound {d : Nat} (p : Nat) (eps : ℚ)
    (force velocity : Vec d → Vec d → Vec d) (b : StableBranch force velocity (eps : ℝ))
    (F V : BoxVec d → BoxVec d → Option (BoxVec d)) (Jk Jd : BoxJacobian d)
    (hF : RootOracle force F) (hV : RootOracle velocity V) (c : FixedBranchPlan d)
    (hk : b.kickRegion = rootDomain c.kick.domain) (hd : b.driftRegion = rootDomain c.drift.domain)
    (O : Phase (BoxVec d) → Option Bool) (hO : BranchDomainOracle b.admitted O)
    (even : ∀ q p, force q (-p) = force q p) (odd : ∀ q p, velocity q (-p) = -velocity q p)
    (a out : Phase (BoxVec d)) (z : Phase (Vec d)) (ha : phaseContains a z)
    (ho : reversibleBoxStep p eps F V Jk Jd c O a = some out) :
    z ∈ b.admitted ∧ phaseContains out (b.step z) ∧ HMC.flip (b.step z) ∈ b.admitted ∧
      b.step (HMC.flip (b.step z)) = HMC.flip z := by
  cases ho1 : O a with
  | none => simp [reversibleBoxStep,ho1] at ho
  | some flag =>
    cases flag with
    | false => simp [reversibleBoxStep,ho1] at ho
    | true =>
      have hz := (hO a z true ha ho1).mp rfl
      cases hs : fixedBranchStep p eps F V Jk Jd c a with
      | none => simp [reversibleBoxStep,ho1,hs] at ho
      | some res =>
        have hb := fixed_branch_step_sound p eps force velocity b F V Jk Jd hF hV c hk hd a z ha hz res hs
        cases hrev : O (boxFlip res.2) with
        | none => simp [reversibleBoxStep,ho1,hs,hrev] at ho
        | some rev =>
          cases rev with
          | false => simp [reversibleBoxStep,ho1,hs,hrev] at ho
          | true =>
            have hy := (hO _ _ true (box_flip_sound _ _ hb.2) hrev).mp rfl
            simp [reversibleBoxStep,ho1,hs,hrev] at ho
            have hcc := ho.1
            have he := ho.2
            have hkr : -b.half z ∈ b.kickRegion := by
              rw [hk]
              exact box_subset_sound _ _ _ hcc.1 (fun i => rat_neg_sound _ _ (hb.1 i))
            have hdr : z.1 ∈ b.driftRegion := by rw [hd]; exact box_subset_sound _ _ _ hcc.2 ha.1
            exact ⟨hz,he ▸ hb.2,hy,stable_step_round_trip b z hz even odd hy hkr hdr⟩

end AxiomInfer.RMHMC

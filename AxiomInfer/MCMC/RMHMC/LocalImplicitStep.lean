import AxiomInfer.MCMC.RMHMC.LocalCertificate

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.HMC

/-- The actual two implicit fixed-point maps of generalized leapfrog. -/
noncomputable def kickMap {d : Nat} (force : Vec d → Vec d → Vec d) (eps : ℝ) (q p r : Vec d) : Vec d :=
  fun i => p i-eps/2*force q r i

noncomputable def driftMap {d : Nat} (velocity : Vec d → Vec d → Vec d) (eps : ℝ) (q r x : Vec d) : Vec d :=
  fun i => q i+eps/2*(velocity q r i+velocity x r i)

def boxKickMap {d : Nat} (p : Nat) (eps : ℚ)
    (force : BoxVec d → BoxVec d → Option (BoxVec d)) (q momentum r : BoxVec d) : Option (BoxVec d) := do
  let f ← force q r
  return boxAdd p momentum (boxScale (fun _ => -(eps/2)) f)

def boxDriftMap {d : Nat} (p : Nat) (eps : ℚ)
    (velocity : BoxVec d → BoxVec d → Option (BoxVec d)) (q r x : BoxVec d) : Option (BoxVec d) := do
  let v ← velocity q r
  let w ← velocity x r
  return boxAdd p q (boxScale (fun _ => eps/2) (boxAdd p v w))

theorem box_kick_map_sound {d : Nat} (p : Nat) (eps : ℚ) (force : Vec d → Vec d → Vec d)
    (F : BoxVec d → BoxVec d → Option (BoxVec d)) (hF : RootOracle force F)
    (q m r out : BoxVec d) (qr mr rr : Vec d) (hq : boxContains q qr) (hm : boxContains m mr) (hr : boxContains r rr)
    (ho : boxKickMap p eps F q m r = some out) : boxContains out (kickMap force (eps : ℝ) qr mr rr) := by
  cases h : F q r with
  | none => simp [boxKickMap,h] at ho
  | some f =>
    have he : boxAdd p m (boxScale (fun _ => -(eps/2)) f) = out := by simpa [boxKickMap,h] using ho
    rw [← he]
    have hf := hF q r qr rr f hq hr h
    have hs := box_scale_sound (fun _ : Fin d => -(eps/2)) f _ hf
    have hadd := box_add_sound p _ _ _ _ hm hs
    intro i
    convert hadd i using 1
    simp [kickMap]
    ring

theorem box_drift_map_sound {d : Nat} (p : Nat) (eps : ℚ) (velocity : Vec d → Vec d → Vec d)
    (V : BoxVec d → BoxVec d → Option (BoxVec d)) (hV : RootOracle velocity V)
    (q r x out : BoxVec d) (qr rr xr : Vec d) (hq : boxContains q qr) (hr : boxContains r rr) (hx : boxContains x xr)
    (ho : boxDriftMap p eps V q r x = some out) : boxContains out (driftMap velocity (eps : ℝ) qr rr xr) := by
  cases h1 : V q r with
  | none => simp [boxDriftMap,h1] at ho
  | some v =>
    cases h2 : V x r with
    | none => simp [boxDriftMap,h1,h2] at ho
    | some w =>
      have he : boxAdd p q (boxScale (fun _ => eps/2) (boxAdd p v w)) = out := by simpa [boxDriftMap,h1,h2] using ho
      rw [← he]
      have hv := hV q r qr rr v hq hr h1
      have hw := hV x r xr rr w hx hr h2
      have ha := box_add_sound p _ _ _ _ hv hw
      have hs := box_scale_sound (fun _ : Fin d => eps/2) _ _ ha
      have hadd := box_add_sound p _ _ _ _ hq hs
      intro i
      convert hadd i using 1
      simp [driftMap]

/-- Evidence for one exact local branch. Unlike ImplicitOps, this does not
assert existence or uniqueness for every step size and phase point. -/
structure LocalStep {d : Nat} (force velocity : Vec d → Vec d → Vec d) (eps : ℝ) (z : Phase (Vec d)) where
  half : Vec d
  position : Vec d
  kick : kickMap force eps z.1 z.2 half = half
  drift : driftMap velocity eps z.1 half position = position

noncomputable def LocalStep.output {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ} {z : Phase (Vec d)}
    (s : LocalStep force velocity eps z) : Phase (Vec d) :=
  (s.position,fun i => s.half i-eps/2*force s.position s.half i)

theorem reverse_kick_fixed {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ} {z : Phase (Vec d)}
    (s : LocalStep force velocity eps z) : kickMap force (-eps) s.output.1 s.output.2 s.half = s.half := by
  funext i
  simp [kickMap,LocalStep.output]
  ring

theorem reverse_drift_fixed {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ} {z : Phase (Vec d)}
    (s : LocalStep force velocity eps z) : driftMap velocity (-eps) s.position s.half z.1 = z.1 := by
  funext i
  have h := congrFun s.drift i
  simp [driftMap] at h ⊢
  linarith

/-- Sufficient local reverse-branch condition. Both forward intermediate
roots and the reverse solver's selected roots must belong to the same
certified uniqueness domains. Small residuals alone are insufficient. -/
theorem local_step_reverse {d : Nat} {force velocity : Vec d → Vec d → Vec d} {eps : ℝ} {z : Phase (Vec d)}
    (s : LocalStep force velocity eps z) (t : LocalStep force velocity (-eps) s.output)
    (kickDomain driftDomain : Set (Vec d))
    (hk1 : s.half ∈ kickDomain) (hk2 : t.half ∈ kickDomain)
    (hd1 : z.1 ∈ driftDomain) (hd2 : t.position ∈ driftDomain)
    (hk : ∀ a ∈ kickDomain, ∀ b ∈ kickDomain, kickMap force (-eps) s.output.1 s.output.2 a = a →
       kickMap force (-eps) s.output.1 s.output.2 b = b → a = b)
    (hd : ∀ a ∈ driftDomain, ∀ b ∈ driftDomain, driftMap velocity (-eps) s.position s.half a = a →
       driftMap velocity (-eps) s.position s.half b = b → a = b) : t.output = z := by
  have hr : t.half = s.half := hk t.half hk2 s.half hk1 t.kick (reverse_kick_fixed s)
  have he : t.position = z.1 := by
    apply hd t.position hd2 z.1 hd1 _ (reverse_drift_fixed s)
    simpa [LocalStep.output,hr] using t.drift
  apply Prod.ext
  · exact he
  · funext i
    have hh := congrFun s.kick i
    simp [LocalStep.output,he,hr,kickMap] at hh ⊢
    linarith

/-- Use exact unique local roots in the reference; the numerical
certificate can return none rather than invent a root when unresolved. -/
theorem local_unique_from_certificate {d : Nat} (domain image : BoxVec d) (J : Fin d → Fin d → RatInterval) (c : ℚ)
    (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d)
    (h : localContractCheck domain image J c = true)
    (himage : ∀ x ∈ rootDomain domain, boxContains image (F x))
    (hderiv : ∀ x ∈ rootDomain domain, HasFDerivAt F (D x) x)
    (hJ : ∀ x ∈ rootDomain domain, ∀ i j, Contains (J i j).real (D x (Pi.single j (1 : ℝ)) i)) :
    ∀ a ∈ rootDomain domain, ∀ b ∈ rootDomain domain, F a = a → F b = b → a = b := by
  obtain ⟨y,hy,hu⟩ := local_check_root_exists_unique domain image J c F D h himage hderiv hJ
  intro a ha b hb hfa hfb
  exact congrArg Subtype.val ((hu ⟨a,ha⟩ hfa).trans (hu ⟨b,hb⟩ hfb).symm)

end AxiomInfer.RMHMC

import AxiomInfer.SMC.AnnealingDecision
set_option autoImplicit false
namespace AxiomInfer.SMC
open AxiomInfer.Numerics

theorem anneal_unresolved_first (p n : Nat) (t : ℚ) (b : Fin n → RatInterval) (ks : List Nat)
    (h : annealChoose p n t b ks = none) :
    ∃ before k after, ks = before ++ k :: after ∧
      (∀ j ∈ before, essBoxChoice p n t (fun i => annealPowerBox (b i) j) = some true) ∧
      essBoxChoice p n t (fun i => annealPowerBox (b i) k) = none := by
  induction ks with
  | nil => simp [annealChoose] at h
  | cons j js ih =>
    cases he : essBoxChoice p n t (fun i => annealPowerBox (b i) j) with
    | none => exact ⟨[],j,js,rfl,by simp,he⟩
    | some c =>
      cases c with
      | false => simp [annealChoose,he] at h
      | true =>
        obtain ⟨pre,k,post,hh,hpre,hk⟩ := ih (by simpa [annealChoose,he] using h)
        refine ⟨j::pre,k,post,by simp [hh],?_,hk⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact he
        · exact hpre i hi

end AxiomInfer.SMC

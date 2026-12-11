import AxiomInfer.SMC.AnnealingDecision
set_option autoImplicit false
namespace AxiomInfer.SMC
open AxiomInfer.Numerics

theorem anneal_choice_first (p n : Nat) (t : ℚ) (b : Fin n → RatInterval) (ks : List Nat) (k : Nat)
    (h : annealChoose p n t b ks = some (some k)) :
    ∃ before after, ks = before ++ k :: after ∧
      (∀ j ∈ before, essBoxChoice p n t (fun i => annealPowerBox (b i) j) = some true) ∧
      essBoxChoice p n t (fun i => annealPowerBox (b i) k) = some false := by
  induction ks with
  | nil => simp [annealChoose] at h
  | cons j js ih =>
    cases he : essBoxChoice p n t (fun i => annealPowerBox (b i) j) with
    | none => simp [annealChoose,he] at h
    | some c =>
      cases c with
      | false =>
        have eq : j = k := by simpa [annealChoose,he] using h
        subst j
        exact ⟨[],js,rfl,by simp,he⟩
      | true =>
        obtain ⟨pre,post,hh,hpre,hk⟩ := ih (by simpa [annealChoose,he] using h)
        refine ⟨j::pre,post,by simp [hh],?_,hk⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact he
        · exact hpre i hi

end AxiomInfer.SMC

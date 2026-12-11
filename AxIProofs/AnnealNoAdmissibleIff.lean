import AxiomInfer.SMC.AnnealingDecision
set_option autoImplicit false
namespace AxiomInfer.SMC
open AxiomInfer.Numerics

theorem anneal_no_admissible_iff (p n : Nat) (t : ℚ) (b : Fin n → RatInterval) (ks : List Nat) :
    annealChoose p n t b ks = some none ↔
      ∀ k ∈ ks, essBoxChoice p n t (fun i => annealPowerBox (b i) k) = some true := by
  induction ks with
  | nil => simp [annealChoose]
  | cons k ks ih =>
    cases he : essBoxChoice p n t (fun i => annealPowerBox (b i) k) with
    | none => simp [annealChoose,he]
    | some c => cases c <;> simp [annealChoose,he,ih]

end AxiomInfer.SMC

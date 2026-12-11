import AxiomInfer.MCMC.RMHMC.AcceptanceResolution
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics

theorem rat_log_search_append (u a b : Nat → RatInterval) (xs ys : List Nat) :
    ratLogSearch u a b (xs ++ ys) = (ratLogSearch u a b xs).orElse (fun _ => ratLogSearch u a b ys) := by
  induction xs with
  | nil => rfl
  | cons k ks ih => cases h : ratLogDecision (u k) (a k) (b k) <;> simp [ratLogSearch,h,ih]

end AxiomInfer.RMHMC

import AxiomInfer.MCMC.RMHMC.AcceptanceResolution
import AxIProofs.RatLogSearchAppend
set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics

theorem rat_log_search_prefix_hit (u a b : Nat → RatInterval) (xs ys : List Nat) (p : Nat) (r : Bool)
    (h : ratLogSearch u a b xs = some (p,r)) : ratLogSearch u a b (xs ++ ys) = some (p,r) := by
  rw [rat_log_search_append,h]
  rfl

end AxiomInfer.RMHMC

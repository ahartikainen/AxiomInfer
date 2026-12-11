import AxiomInfer.SMC.RealResampling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped BigOperators
namespace AxiomInfer.SMC



theorem bank_smc_real_resample_chunking (p n : Nat) (w : Nat → AxiomInfer.Numerics.RatInterval) (as bs : List AxiomInfer.Numerics.RatInterval) :
    boxRealResample p n w (as++bs) = boxRealResample p n w as ++ boxRealResample p n w bs := by
  simp [boxRealResample]

end AxiomInfer.SMC

import AxIProvider.Contracts
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace AxiomInfer.Provider

open scoped BigOperators

/-- The potential Hessian is the negative of the log-density Hessian.
Construct its columns from the bound provider, not a second model. -/
noncomputable def negativeHessian {d : Nat} {model : Model d} (b : BoundProvider model)
    (q : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => -(b.provider.hvp q (Pi.single j 1) i)

theorem negative_hessian_entry {d : Nat} {model : Model d} (b : BoundProvider model)
    (q : Vec d) (i j : Fin d) :
    negativeHessian b q i j = -((fderiv ℝ b.oracle.eval q) (Pi.single j 1)) i := by
  change -(b.provider.hvp q (Pi.single j 1) i) = _
  rw [(bound_hvp b q (Pi.single j 1)).2]

theorem negative_hessian_mulvec {d : Nat} {model : Model d} (b : BoundProvider model)
    (q v : Vec d) : (negativeHessian b q).mulVec v = -(b.provider.hvp q v) := by
  let D := fderiv ℝ b.oracle.eval q
  have hv : (∑ j : Fin d, v j • Pi.single j (1 : ℝ)) = v := by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  have he (i : Fin d) : D v i = ∑ j, (D (Pi.single j (1 : ℝ))) i * v j := by
    conv_lhs => rw [← hv, map_sum]
    simp [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  funext i
  rw [← (bound_hvp b q v).2]
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, negative_hessian_entry, neg_mul,
    Finset.sum_neg_distrib]
  exact congrArg Neg.neg (he i).symm

noncomputable def coordinatePath {d : Nat} (q : Vec d) (i : Fin d) (t : ℝ) : Vec d :=
  fun j => q j + t * (if j = i then 1 else 0)

theorem coordinate_path_zero {d : Nat} (q : Vec d) (i : Fin d) : coordinatePath q i 0 = q := by
  funext j
  simp [coordinatePath]

theorem coordinate_path_derivative {d : Nat} (q : Vec d) (i : Fin d) :
    HasDerivAt (coordinatePath q i) (fun j => if j = i then 1 else 0) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  simpa [coordinatePath] using ((hasDerivAt_id' (0 : ℝ)).mul_const (if j = i then 1 else 0 : ℝ)).const_add (q j)

theorem provider_logdensity_path_derivative {d : Nat} {model : Model d} (b : BoundProvider model)
    (q : Vec d) (i : Fin d) :
    HasDerivAt (fun t => model.logDensity (coordinatePath q i t)) (b.oracle.eval q i) 0 := by
  have h := (b.oracle.correct q).1.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (coordinate_path_derivative q i) (coordinate_path_zero q i).symm
  rw [(b.oracle.correct q).2] at h
  simpa [Function.comp_def,mul_ite] using h

end AxiomInfer.Provider

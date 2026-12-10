import AxiomInfer.Core.Model
import AxiomInfer.Numerics.VectorInterval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics
open scoped BigOperators

/-- A rational-coefficient scalar polynomial expression. No unchecked AD
payload is supplied by the caller. Repeated differentiation uses the same
expression tree as the primal evaluation. -/
inductive PolyExpr where
  | constant : ℚ → PolyExpr
  | var : PolyExpr
  | add : PolyExpr → PolyExpr → PolyExpr
  | mul : PolyExpr → PolyExpr → PolyExpr
  deriving Repr

noncomputable def PolyExpr.eval : PolyExpr → ℝ → ℝ
  | .constant c, _ => c
  | .var, x => x
  | .add a b, x => a.eval x + b.eval x
  | .mul a b, x => a.eval x * b.eval x

def PolyExpr.diff : PolyExpr → PolyExpr
  | .constant _ => .constant 0
  | .var => .constant 1
  | .add a b => .add a.diff b.diff
  | .mul a b => .add (.mul a.diff b) (.mul a b.diff)

def PolyExpr.box : PolyExpr → RatInterval → RatInterval
  | .constant c, _ => RatInterval.point c
  | .var, x => x
  | .add a b, x => (a.box x).add (b.box x)
  | .mul a b, x => (a.box x).mul (b.box x)

theorem poly_diff_sound (e : PolyExpr) (x : ℝ) : HasDerivAt e.eval (e.diff.eval x) x := by
  induction e with
  | constant c => simpa [PolyExpr.eval, PolyExpr.diff] using hasDerivAt_const x (c : ℝ)
  | var =>
    change HasDerivAt (fun y : ℝ => y) ((1 : ℚ) : ℝ) x
    rw [Rat.cast_one]
    exact hasDerivAt_id x
  | add a b ha hb => exact HasDerivAt.add ha hb
  | mul a b ha hb =>
    change HasDerivAt (fun y => a.eval y * b.eval y) (a.diff.eval x * b.eval x + a.eval x * b.diff.eval x) x
    exact HasDerivAt.mul ha hb

theorem poly_box_sound (e : PolyExpr) (a : RatInterval) (x : ℝ) (hx : Contains a.real x) :
    Contains (e.box a).real (e.eval x) := by
  induction e with
  | constant c => exact rat_point_sound c
  | var => exact hx
  | add a b ha hb => exact rat_add_sound _ _ _ _ ha hb
  | mul a b ha hb => exact rat_mul_sound _ _ _ _ ha hb

/-- Negative log density is a sum of scalar polynomials. The Hessian of
this exact potential, rather than a diagonal approximation, is diagonal. -/
abbrev SeparablePolynomial (d : Nat) := Fin d → PolyExpr

noncomputable def polynomialModel {d : Nat} (e : SeparablePolynomial d) : Model d :=
  ⟨fun q => -(∑ i, (e i).eval (q i))⟩

noncomputable def polynomialGradient {d : Nat} (e : SeparablePolynomial d) (q : Vec d) : Vec d :=
  fun i => -(e i).diff.eval (q i)

noncomputable def polynomialCurvature {d : Nat} (e : SeparablePolynomial d) (q : Vec d) : Vec d :=
  fun i => (e i).diff.diff.eval (q i)

noncomputable def polynomialThird {d : Nat} (e : SeparablePolynomial d) (q : Vec d) : Vec d :=
  fun i => (e i).diff.diff.diff.eval (q i)

/-- The diagonal continuous linear map used by actual Frechet derivatives. -/
noncomputable def coordinateLinear {d : Nat} (a : Vec d) : Vec d →L[ℝ] Vec d :=
  ContinuousLinearMap.pi (fun i => a i • ContinuousLinearMap.proj i)

theorem coordinate_linear_apply {d : Nat} (a v : Vec d) (i : Fin d) :
    coordinateLinear a v i = a i * v i := by
  simp [coordinateLinear]

theorem polynomial_gradient_correct {d : Nat} (e : SeparablePolynomial d) (q : Vec d) :
    GradientAt (polynomialModel e) q (polynomialGradient e q) := by
  let D : Vec d →L[ℝ] ℝ := -(∑ i, (e i).diff.eval (q i) • ContinuousLinearMap.proj i)
  have h : HasFDerivAt (polynomialModel e).logDensity D q := by
    have hs (i : Fin d) : HasFDerivAt (fun x : Vec d => (e i).eval (x i))
        ((e i).diff.eval (q i) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) q := by
      exact (poly_diff_sound (e i) (q i)).comp_hasFDerivAt q (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt
    exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hs i)).neg
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [h.fderiv]
  simp [D, polynomialGradient, Finset.sum_neg_distrib]

theorem polynomial_hessian_correct {d : Nat} (e : SeparablePolynomial d) (q v : Vec d) :
    HessianVectorAt (polynomialGradient e) q v (fun i => -polynomialCurvature e q i * v i) := by
  have h : HasFDerivAt (polynomialGradient e) (coordinateLinear (fun i => -polynomialCurvature e q i)) q := by
    apply hasFDerivAt_pi.mpr
    intro i
    have hh := (HasDerivAt.neg (poly_diff_sound (e i).diff (q i))).comp_hasFDerivAt q (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt
    exact hh
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  funext i
  exact coordinate_linear_apply _ _ _

theorem polynomial_curvature_derivative {d : Nat} (e : SeparablePolynomial d) (q : Vec d) :
    HasFDerivAt (polynomialCurvature e) (coordinateLinear (polynomialThird e q)) q := by
  apply hasFDerivAt_pi.mpr
  intro i
  have hh := (poly_diff_sound (e i).diff.diff (q i)).comp_hasFDerivAt q (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt
  exact hh

end AxiomInfer.RMHMC

import AxiomInfer.MCMC.RMHMC.PolynomialModel
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Order.Star.Real

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics
open scoped BigOperators

/-- A single rational polynomial in all d coordinates. Unlike a sum of
univariate expressions this representation includes arbitrary products
of different coordinates. The same tree defines the value and derivatives. -/
inductive MultiPoly (d : Nat) where
  | constant : ℚ → MultiPoly d
  | var : Fin d → MultiPoly d
  | add : MultiPoly d → MultiPoly d → MultiPoly d
  | mul : MultiPoly d → MultiPoly d → MultiPoly d
  deriving Repr

noncomputable def MultiPoly.eval {d : Nat} : MultiPoly d → Vec d → ℝ
  | .constant c, _ => c
  | .var i, q => q i
  | .add a b, q => a.eval q + b.eval q
  | .mul a b, q => a.eval q * b.eval q

def MultiPoly.diff {d : Nat} (i : Fin d) : MultiPoly d → MultiPoly d
  | .constant _ => .constant 0
  | .var j => .constant (if i = j then 1 else 0)
  | .add a b => .add (a.diff i) (b.diff i)
  | .mul a b => .add (.mul (a.diff i) b) (.mul a (b.diff i))

def MultiPoly.box {d : Nat} : MultiPoly d → (Fin d → RatInterval) → RatInterval
  | .constant c, _ => RatInterval.point c
  | .var i, q => q i
  | .add a b, q => (a.box q).add (b.box q)
  | .mul a b, q => (a.box q).mul (b.box q)

theorem multi_poly_box_sound {d : Nat} (e : MultiPoly d) (a : Fin d → RatInterval) (q : Vec d)
    (hq : ∀ i, Contains (a i).real (q i)) : Contains (e.box a).real (e.eval q) := by
  induction e with
  | constant c => exact rat_point_sound c
  | var i => exact hq i
  | add a b ha hb => exact rat_add_sound _ _ _ _ ha hb
  | mul a b ha hb => exact rat_mul_sound _ _ _ _ ha hb

/-- The actual Frechet derivative is the linear form of the symbolic
partial derivatives. No supplied gradient or finite difference. -/
noncomputable def multiPolyLinear {d : Nat} (e : MultiPoly d) (q : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i, (e.diff i).eval q • ContinuousLinearMap.proj i

theorem multi_poly_linear_apply {d : Nat} (e : MultiPoly d) (q v : Vec d) :
    multiPolyLinear e q v = ∑ i, (e.diff i).eval q * v i := by
  simp [multiPolyLinear]

theorem multi_poly_derivative {d : Nat} (e : MultiPoly d) (q : Vec d) :
    HasFDerivAt e.eval (multiPolyLinear e q) q := by
  induction e with
  | constant c =>
    have h : multiPolyLinear (.constant c) q = 0 := by
      ext v
      simp [multiPolyLinear, MultiPoly.diff, MultiPoly.eval]
    rw [h]
    exact hasFDerivAt_const (c : ℝ) q
  | var j =>
    have h : multiPolyLinear (.var j) q = (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ) := by
      ext v
      rw [multi_poly_linear_apply]
      have he (i : Fin d) : ((MultiPoly.var j).diff i).eval q = if i = j then 1 else 0 := by
        by_cases hij : i = j <;> simp [MultiPoly.diff, MultiPoly.eval, hij]
      simp only [he, ite_mul, one_mul, zero_mul]
      simp
    rw [h]
    exact (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ).hasFDerivAt
  | add a b ha hb =>
    have h : multiPolyLinear (.add a b) q = multiPolyLinear a q + multiPolyLinear b q := by
      ext v
      simp only [multi_poly_linear_apply, ContinuousLinearMap.add_apply, MultiPoly.diff, MultiPoly.eval]
      simp only [add_mul, Finset.sum_add_distrib]
    rw [h]
    exact ha.add hb
  | mul a b ha hb =>
    have h : multiPolyLinear (.mul a b) q = a.eval q • multiPolyLinear b q + b.eval q • multiPolyLinear a q := by
      ext v
      simp only [multi_poly_linear_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, MultiPoly.diff, MultiPoly.eval]
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h]
    exact ha.mul hb

/-- Equality of evaluated mixed partials follows directly by structural
induction; it is not an assumption of an eigensolver or a symmetry repair. -/
theorem multi_poly_mixed_symmetric {d : Nat} (e : MultiPoly d) (i j : Fin d) (q : Vec d) :
    ((e.diff i).diff j).eval q = ((e.diff j).diff i).eval q := by
  induction e with
  | constant c => rfl
  | var k => simp [MultiPoly.diff, MultiPoly.eval]
  | add a b ha hb => simp only [MultiPoly.diff, MultiPoly.eval, ha, hb]
  | mul a b ha hb =>
    simp only [MultiPoly.diff, MultiPoly.eval]
    rw [ha,hb]
    ring

noncomputable def coupledModel {d : Nat} (e : MultiPoly d) : Model d := ⟨fun q => -e.eval q⟩

noncomputable def coupledGradient {d : Nat} (e : MultiPoly d) (q : Vec d) : Vec d :=
  fun i => -(e.diff i).eval q

/-- Hessian of the negative log density (the potential). -/
noncomputable def coupledHessian {d : Nat} (e : MultiPoly d) (q : Vec d) : Fin d → Fin d → ℝ :=
  fun i j => ((e.diff i).diff j).eval q

noncomputable def coupledThird {d : Nat} (e : MultiPoly d) (q : Vec d) : Fin d → Fin d → Fin d → ℝ :=
  fun i j k => (((e.diff i).diff j).diff k).eval q

theorem coupled_gradient_correct {d : Nat} (e : MultiPoly d) (q : Vec d) :
    GradientAt (coupledModel e) q (coupledGradient e q) := by
  have h := (multi_poly_derivative e q).neg
  change DifferentiableAt ℝ (fun x => -e.eval x) q ∧ _
  refine ⟨h.differentiableAt, fun v => ?_⟩
  change fderiv ℝ (-e.eval) q v = _
  rw [h.fderiv]
  simp [coupledGradient, multi_poly_linear_apply, Finset.sum_neg_distrib]

noncomputable def coupledGradientLinear {d : Nat} (e : MultiPoly d) (q : Vec d) : Vec d →L[ℝ] Vec d :=
  ContinuousLinearMap.pi (fun i => -(multiPolyLinear (e.diff i) q))

theorem coupled_gradient_derivative {d : Nat} (e : MultiPoly d) (q : Vec d) :
    HasFDerivAt (coupledGradient e) (coupledGradientLinear e q) q := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact (multi_poly_derivative (e.diff i) q).neg

theorem coupled_hessian_vector_correct {d : Nat} (e : MultiPoly d) (q v : Vec d) :
    HessianVectorAt (coupledGradient e) q v (fun i => -(∑ j, coupledHessian e q i j * v j)) := by
  have h := coupled_gradient_derivative e q
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  funext i
  simp [coupledGradientLinear, multi_poly_linear_apply, coupledHessian]

theorem coupled_hessian_symmetric {d : Nat} (e : MultiPoly d) (q : Vec d) (i j : Fin d) :
    coupledHessian e q i j = coupledHessian e q j i :=
  multi_poly_mixed_symmetric e i j q

/-- Explicit Hermitian certificate for the dense spectral interface. -/
theorem coupled_hessian_hermitian {d : Nat} (e : MultiPoly d) (q : Vec d) :
    (Matrix.of (coupledHessian e q)).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simpa using coupled_hessian_symmetric e q j i

noncomputable def coupledHessianLinear {d : Nat} (e : MultiPoly d) (q : Vec d) :
    Vec d →L[ℝ] (Fin d → Fin d → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (fun j => multiPolyLinear ((e.diff i).diff j) q))

theorem coupled_hessian_derivative {d : Nat} (e : MultiPoly d) (q : Vec d) :
    HasFDerivAt (coupledHessian e) (coupledHessianLinear e q) q := by
  apply hasFDerivAt_pi.mpr
  intro i
  apply hasFDerivAt_pi.mpr
  intro j
  exact multi_poly_derivative ((e.diff i).diff j) q

theorem coupled_hessian_linear_apply {d : Nat} (e : MultiPoly d) (q v : Vec d) (i j : Fin d) :
    coupledHessianLinear e q v i j = ∑ k, coupledThird e q i j k * v k := by
  simp [coupledHessianLinear, multi_poly_linear_apply, coupledThird]

/-- Third derivatives agree with the actual Frechet derivative of every
Hessian entry; the directional matrix derivative is obtained by contraction. -/
theorem coupled_hessian_entry_derivative {d : Nat} (e : MultiPoly d) (q v : Vec d) (i j : Fin d) :
    fderiv ℝ (fun x => coupledHessian e x i j) q v = ∑ k, coupledThird e q i j k * v k := by
  have h := multi_poly_derivative ((e.diff i).diff j) q
  change fderiv ℝ ((e.diff i).diff j).eval q v = _
  rw [h.fderiv, multi_poly_linear_apply]
  rfl

theorem coupled_hessian_entry_differentiable {d : Nat} (e : MultiPoly d) (q : Vec d) (i j : Fin d) :
    DifferentiableAt ℝ (fun x => coupledHessian e x i j) q :=
  (multi_poly_derivative ((e.diff i).diff j) q).differentiableAt

structure CoupledDerivativeBox (d : Nat) where
  potential : RatInterval
  gradient : Fin d → RatInterval
  hessian : Fin d → Fin d → RatInterval
  third : Fin d → Fin d → Fin d → RatInterval

/-- Evaluate the potential, log-density gradient, dense potential Hessian
and third derivative tensor on one common input box. -/
def coupledDerivativeBox {d : Nat} (e : MultiPoly d) (a : Fin d → RatInterval) : CoupledDerivativeBox d :=
  ⟨e.box a, fun i => ((e.diff i).box a).neg,
    fun i j => ((e.diff i).diff j).box a,
    fun i j k => (((e.diff i).diff j).diff k).box a⟩

theorem coupled_derivative_box_sound {d : Nat} (e : MultiPoly d) (a : Fin d → RatInterval) (q : Vec d)
    (hq : ∀ i, Contains (a i).real (q i)) :
    Contains (coupledDerivativeBox e a).potential.real (e.eval q) ∧
    (∀ i, Contains ((coupledDerivativeBox e a).gradient i).real (coupledGradient e q i)) ∧
    (∀ i j, Contains ((coupledDerivativeBox e a).hessian i j).real (coupledHessian e q i j)) ∧
    (∀ i j k, Contains ((coupledDerivativeBox e a).third i j k).real (coupledThird e q i j k)) := by
  refine ⟨multi_poly_box_sound e a q hq, ?_, ?_, ?_⟩
  · intro i
    exact rat_neg_sound _ _ (multi_poly_box_sound (e.diff i) a q hq)
  · intro i j
    exact multi_poly_box_sound ((e.diff i).diff j) a q hq
  · intro i j k
    exact multi_poly_box_sound (((e.diff i).diff j).diff k) a q hq

/-- Dense Hessian-vector enclosure, with no diagonal approximation. -/
def coupledHessianVectorBox {d : Nat} (bits : Nat) (e : MultiPoly d) (a v : Fin d → RatInterval) : Fin d → RatInterval :=
  fun i => (vectorDot bits ((coupledDerivativeBox e a).hessian i) v).neg

theorem coupled_hessian_vector_box_sound {d : Nat} (bits : Nat) (e : MultiPoly d) (a v : Fin d → RatInterval)
    (q w : Vec d) (hq : ∀ i, Contains (a i).real (q i)) (hw : ∀ i, Contains (v i).real (w i)) :
    ∀ i, Contains (coupledHessianVectorBox bits e a v i).real ((fderiv ℝ (coupledGradient e) q) w i) := by
  have h := (coupled_hessian_vector_correct e q w).2
  rw [h]
  intro i
  exact rat_neg_sound _ _ (vector_dot_sound bits _ _ _ _ (fun j => (coupled_derivative_box_sound e a q hq).2.2.1 i j) hw)

/-- Directional derivative of the Hessian, contracted from the third
partial tensor using the same index order as the mathematical derivative. -/
def coupledHessianRateBox {d : Nat} (bits : Nat) (e : MultiPoly d) (a v : Fin d → RatInterval) : Fin d → Fin d → RatInterval :=
  fun i j => vectorDot bits ((coupledDerivativeBox e a).third i j) v

theorem coupled_hessian_rate_box_sound {d : Nat} (bits : Nat) (e : MultiPoly d) (a v : Fin d → RatInterval)
    (q w : Vec d) (hq : ∀ i, Contains (a i).real (q i)) (hw : ∀ i, Contains (v i).real (w i)) :
    ∀ i j, Contains (coupledHessianRateBox bits e a v i j).real (fderiv ℝ (fun x => coupledHessian e x i j) q w) := by
  intro i j
  rw [coupled_hessian_entry_derivative]
  exact vector_dot_sound bits _ _ _ _ (fun k => (coupled_derivative_box_sound e a q hq).2.2.2 i j k) hw

end AxiomInfer.RMHMC

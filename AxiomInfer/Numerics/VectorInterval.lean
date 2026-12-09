import AxiomInfer.Numerics.RationalInterval
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace AxiomInfer.Numerics

/-- Executable interval sum in deterministic index order. Each addition
is rounded outwards at the specified binary grid budget. -/
def vectorSum (p : Nat) : (n : Nat) → (Fin n → RatInterval) → RatInterval
  | 0, _ => RatInterval.point 0
  | n+1, a => ((a 0).add (vectorSum p n (fun i => a i.succ))).regrid p

theorem vector_sum_sound (p n : Nat) (a : Fin n → RatInterval) (x : Fin n → ℝ)
    (h : ∀ i, Contains (a i).real (x i)) : Contains (vectorSum p n a).real (∑ i, x i) := by
  induction n with
  | zero => simpa [vectorSum] using rat_point_sound 0
  | succ n ih =>
    rw [Fin.sum_univ_succ, vectorSum]
    exact rat_regrid_sound p _ _ (rat_add_sound _ _ _ _ (h 0) (ih _ _ (fun i => h i.succ)))

def vectorDot {n : Nat} (p : Nat) (a b : Fin n → RatInterval) : RatInterval :=
  vectorSum p n (fun i => (a i).mul (b i))

theorem vector_dot_sound {n : Nat} (p : Nat) (a b : Fin n → RatInterval) (x y : Fin n → ℝ)
    (hx : ∀ i, Contains (a i).real (x i)) (hy : ∀ i, Contains (b i).real (y i)) :
    Contains (vectorDot p a b).real (∑ i, x i * y i) :=
  vector_sum_sound p n _ _ (fun i => rat_mul_sound _ _ _ _ (hx i) (hy i))

/-- An executable dense matrix-vector product. A different tiling or
reduction order must independently preserve the enclosure contract. -/
def matrixVector {m n : Nat} (p : Nat) (a : Fin m → Fin n → RatInterval)
    (b : Fin n → RatInterval) : Fin m → RatInterval := fun i => vectorDot p (a i) b

theorem matrix_vector_sound {m n : Nat} (p : Nat) (a : Fin m → Fin n → RatInterval)
    (b : Fin n → RatInterval) (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (ha : ∀ i j, Contains (a i j).real (A i j)) (hx : ∀ j, Contains (b j).real (x j)) :
    ∀ i, Contains (matrixVector p a b i).real (∑ j, A i j * x j) :=
  fun i => vector_dot_sound p _ _ _ _ (ha i) hx

end AxiomInfer.Numerics

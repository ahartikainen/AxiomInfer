import AxiomInfer.Variational.ELBO
import AxiomInfer.Numerics.VectorInterval

set_option autoImplicit false

namespace AxiomInfer.Variational

open AxiomInfer.Numerics

/-- Full-rank affine reparameterization on a fixed noise draw. Matrix
entries can be intervals from a factorization oracle. -/
def boxAffine {d : Nat} (p : Nat) (mu : Fin d → RatInterval)
    (factor : Fin d → Fin d → RatInterval) (noise : Fin d → RatInterval) : Fin d → RatInterval :=
  fun i => ((mu i).add (matrixVector p factor noise i)).regrid p

theorem box_affine_sound {d : Nat} (p : Nat) (mu : Fin d → RatInterval)
    (factor : Fin d → Fin d → RatInterval) (noise : Fin d → RatInterval)
    (m e : Fin d → ℝ) (L : Fin d → Fin d → ℝ)
    (hm : ∀ i, Contains (mu i).real (m i)) (he : ∀ i, Contains (noise i).real (e i))
    (hL : ∀ i j, Contains (factor i j).real (L i j)) :
    ∀ i, Contains (boxAffine p mu factor noise i).real (m i + ∑ j, L i j * e j) := by
  intro i
  exact rat_regrid_sound p _ _ (rat_add_sound _ _ _ _ (hm i) (matrix_vector_sound p _ _ _ _ hL he i))

/-- Mean-field specialization; avoids the dense matrix-vector product. -/
def boxMeanField {d : Nat} (p : Nat) (mu sigma noise : Fin d → RatInterval) : Fin d → RatInterval :=
  fun i => ((mu i).add ((sigma i).mul (noise i))).regrid p

theorem box_mean_field_sound {d : Nat} (p : Nat) (mu sigma noise : Fin d → RatInterval)
    (m s e : Fin d → ℝ) (hm : ∀ i, Contains (mu i).real (m i))
    (hs : ∀ i, Contains (sigma i).real (s i)) (he : ∀ i, Contains (noise i).real (e i)) :
    ∀ i, Contains (boxMeanField p mu sigma noise i).real (reparameterize m s e i) := by
  intro i
  exact rat_regrid_sound p _ _ (rat_add_sound _ _ _ _ (hm i) (rat_mul_sound _ _ _ _ (hs i) (he i)))

/-- Enclose an actual finite Monte Carlo average of ELBO contributions.
This quantifies numerical error only, not the Monte Carlo estimation
error or correctness of differentiation under an integral. -/
def boxMean (p n : Nat) (xs : Fin n → RatInterval) : Option RatInterval :=
  if n = 0 then none else (vectorSum p n xs).divPositive (RatInterval.point n)

theorem box_mean_sound (p n : Nat) (xs : Fin n → RatInterval) (x : Fin n → ℝ)
    (hx : ∀ i, Contains (xs i).real (x i)) (a : RatInterval) (h : boxMean p n xs = some a) :
    Contains a.real ((∑ i, x i)/(n : ℝ)) := by
  unfold boxMean at h
  split at h
  next => contradiction
  next hn =>
    have hp := rat_point_sound (n : ℚ)
    push_cast at hp
    exact rat_div_positive_sound _ _ _ _ _ (vector_sum_sound p n xs x hx) hp h

theorem box_mean_empty (p : Nat) (xs : Fin 0 → RatInterval) : boxMean p 0 xs = none := by
  simp [boxMean]

end AxiomInfer.Variational

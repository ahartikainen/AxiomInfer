import AxiomInfer.MCMC.RMHMC.ImplicitResidual
import AxiomInfer.Core.Model
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Rat.BigOperators

set_option autoImplicit false
namespace AxiomInfer.RMHMC

open AxiomInfer.Numerics
open scoped NNReal

/-- The sum of coordinate residual bounds dominates the sup-norm
residual, including dimension zero. A tighter max reduction can refine
this later. All arithmetic is rational and executable. -/
def vectorResidual {d : Nat} (x : Fin d → ℚ) (fx : Fin d → RatInterval) : ℚ :=
  ∑ i,residualRadius (x i) (fx i)

theorem vector_residual_nonneg {d : Nat} (x : Fin d → ℚ) (fx : Fin d → RatInterval) :
    0 ≤ vectorResidual x fx := Finset.sum_nonneg (fun i _ => residual_radius_nonneg _ _)

theorem vector_residual_sound {d : Nat} (x : Fin d → ℚ) (fx : Fin d → RatInterval) (y : Vec d)
    (hy : ∀ i, Contains (fx i).real (y i)) : dist (fun i => (x i : ℝ)) y ≤ (vectorResidual x fx : ℝ) := by
  have hp : (0 : ℝ) ≤ vectorResidual x fx := by exact_mod_cast vector_residual_nonneg x fx
  apply (dist_pi_le_iff hp).2
  intro i
  rw [Real.dist_eq]
  apply le_trans (residual_radius_sound _ _ _ (hy i))
  exact_mod_cast (Finset.single_le_sum (fun j _ => residual_radius_nonneg (x j) (fx j)) (Finset.mem_univ i))

/-- Banach fixed-point theorem discharges existence and uniqueness on
all of finite-dimensional real space when global contraction is proved.
Local contraction requires a certified forward-invariant complete set. -/
theorem vector_root_exists_unique {d : Nat} (F : Vec d → Vec d) (k : ℝ≥0)
    (hc : ContractingWith k F) : ∃! root, F root = root := by
  refine ⟨ContractingWith.fixedPoint F hc, ContractingWith.fixedPoint_isFixedPt hc, ?_⟩
  intro x hx
  exact ContractingWith.fixedPoint_unique hc hx

/-- Construct the actual rational vector bracket after evaluating the
fixed-point map at an approximate rational iterate. -/
def vectorRootBox {d : Nat} (x : Fin d → ℚ) (c : ℚ) (fx : Fin d → RatInterval) :
    Option (Fin d → RatInterval) :=
  if h : 0 ≤ c ∧ c < 1 then
    let r := vectorResidual x fx/(1-c)
    some (fun i => ⟨x i-r,x i+r,by
      have hr : 0 ≤ r := div_nonneg (vector_residual_nonneg x fx) (sub_nonneg.mpr h.2.le)
      linarith⟩)
  else none

theorem vector_root_box_sound {d : Nat} (F : Vec d → Vec d) (k : ℝ≥0) (hc : ContractingWith k F)
    (x : Fin d → ℚ) (c : ℚ) (fx out : Fin d → RatInterval)
    (hk : (k : ℝ) = (c : ℝ))
    (hfx : ∀ i, Contains (fx i).real (F (fun j => (x j : ℝ)) i))
    (ho : vectorRootBox x c fx = some out) :
    ∀ i, Contains (out i).real (ContractingWith.fixedPoint F hc i) := by
  unfold vectorRootBox at ho
  split at ho
  next h =>
    rw [← Option.some.inj ho]
    have hp : (0 : ℝ) < 1-(c : ℝ) := by exact sub_pos.mpr (by exact_mod_cast h.2)
    have hb := ContractingWith.dist_fixedPoint_le hc (fun i => (x i : ℝ))
    rw [hk] at hb
    have hh := le_trans hb (div_le_div_of_nonneg_right (vector_residual_sound x fx _ hfx) hp.le)
    have hr : (0 : ℝ) ≤ (vectorResidual x fx : ℝ)/(1-(c : ℝ)) :=
      div_nonneg (by exact_mod_cast vector_residual_nonneg x fx) hp.le
    intro i
    have hcoord := (dist_pi_le_iff hr).mp hh i
    rw [Real.dist_eq] at hcoord
    change (↑(x i-vectorResidual x fx/(1-c)) : ℝ) ≤ ContractingWith.fixedPoint F hc i ∧
      ContractingWith.fixedPoint F hc i ≤ (↑(x i+vectorResidual x fx/(1-c)) : ℝ)
    push_cast
    obtain ⟨hl,hu⟩ := abs_le.mp hcoord
    constructor <;> linarith
  next => contradiction

end AxiomInfer.RMHMC

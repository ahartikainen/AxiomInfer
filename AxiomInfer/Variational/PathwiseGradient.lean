import AxiomInfer.Variational.NumericalAffine
import AxiomInfer.Core.Model
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

set_option autoImplicit false
namespace AxiomInfer.Variational

open AxiomInfer.Numerics

/-- Mean-field Gaussian pathwise objective, up to a fixed noise-dependent
constant. Positive scale is parameterized by log standard deviation. -/
noncomputable def meanFieldTheta {d : Nat} (mu logScale noise : Vec d) : Vec d :=
  fun i => mu i + Real.exp (logScale i)*noise i

noncomputable def meanFieldPath {d : Nat} (mu logScale noise dm ds : Vec d) (t : ℝ) : Vec d :=
  meanFieldTheta (fun i => mu i+t*dm i) (fun i => logScale i+t*ds i) noise

noncomputable def meanFieldSample {d : Nat} (model : Model d) (mu logScale noise : Vec d) : ℝ :=
  model.logDensity (meanFieldTheta mu logScale noise) + ∑ i,logScale i

/-- Differentiate the actual deterministic reparameterized path. This
is not differentiation under an expectation. -/
theorem mean_field_path_derivative {d : Nat} (mu logScale noise dm ds : Vec d) :
    HasDerivAt (meanFieldPath mu logScale noise dm ds)
      (fun i => dm i + Real.exp (logScale i)*noise i*ds i) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have hm : HasDerivAt (fun t : ℝ => mu i+t*dm i) (dm i) 0 := by
    simpa only [zero_add,id_eq,one_mul] using (hasDerivAt_const (0 : ℝ) (mu i)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (dm i))
  have hs : HasDerivAt (fun t : ℝ => logScale i+t*ds i) (ds i) 0 := by
    simpa only [zero_add,id_eq,one_mul] using (hasDerivAt_const (0 : ℝ) (logScale i)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (ds i))
  have h := hm.add (hs.exp.mul_const (noise i))
  convert h using 1
  · rfl
  · simp; ring

/-- Explicit pathwise gradient for a fixed base noise draw. The entropy
term contributes exactly +1 to each log-scale gradient coordinate. -/
theorem mean_field_sample_derivative {d : Nat} (model : Model d) (mu logScale noise dm ds grad : Vec d)
    (hg : GradientAt model (meanFieldTheta mu logScale noise) grad) :
    HasDerivAt (fun t : ℝ => meanFieldSample model (fun i => mu i+t*dm i)
      (fun i => logScale i+t*ds i) noise)
      (∑ i,grad i*dm i + ∑ i,(grad i*Real.exp (logScale i)*noise i+1)*ds i) 0 := by
  have ht := mean_field_path_derivative mu logScale noise dm ds
  have h0 : meanFieldPath mu logScale noise dm ds 0 = meanFieldTheta mu logScale noise := by
    funext i; simp [meanFieldPath,meanFieldTheta]
  have hm := hg.1.hasFDerivAt
  rw [← h0] at hm
  have hcomp := hm.comp_hasDerivAt 0 ht
  rw [h0,hg.2] at hcomp
  have hs : HasDerivAt (fun t : ℝ => ∑ i,(logScale i+t*ds i)) (∑ i,ds i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [zero_add,id_eq,one_mul] using (hasDerivAt_const (0 : ℝ) (logScale i)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (ds i))
  have h := hcomp.add hs
  convert h using 1
  · rfl
  · simp only [mul_add,Finset.sum_add_distrib,add_mul,one_mul]
    rw [add_assoc]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Full-rank affine sample, parameterized by a lower-triangular factor
with log-diagonal and unconstrained strict-lower entries. Upper entries
are ignored, so they cannot affect the sample. -/
noncomputable def factorEntry {d : Nat} (logDiag : Vec d) (lower : Fin d → Fin d → ℝ)
    (i j : Fin d) : ℝ := if j < i then lower i j else if i = j then Real.exp (logDiag i) else 0

noncomputable def fullRankTheta {d : Nat} (mu logDiag noise : Vec d) (lower : Fin d → Fin d → ℝ) : Vec d :=
  fun i => mu i+∑ j,factorEntry logDiag lower i j*noise j

noncomputable def factorTangent {d : Nat} (logDiag dl : Vec d) (dLower : Fin d → Fin d → ℝ)
    (i j : Fin d) : ℝ := if j < i then dLower i j else if i = j then Real.exp (logDiag i)*dl i else 0

noncomputable def fullRankPath {d : Nat} (mu logDiag noise dm dl : Vec d)
    (lower dLower : Fin d → Fin d → ℝ) (t : ℝ) : Vec d :=
  fullRankTheta (fun i => mu i+t*dm i) (fun i => logDiag i+t*dl i) noise (fun i j => lower i j+t*dLower i j)

noncomputable def fullRankSample {d : Nat} (model : Model d) (mu logDiag noise : Vec d)
    (lower : Fin d → Fin d → ℝ) : ℝ := model.logDensity (fullRankTheta mu logDiag noise lower)+∑ i,logDiag i

theorem factor_entry_derivative {d : Nat} (logDiag dl : Vec d) (lower dLower : Fin d → Fin d → ℝ)
    (i j : Fin d) : HasDerivAt (fun t : ℝ => factorEntry (fun k => logDiag k+t*dl k)
      (fun k l => lower k l+t*dLower k l) i j) (factorTangent logDiag dl dLower i j) 0 := by
  by_cases hlt : j < i
  · simp only [factorEntry,factorTangent,hlt,ite_true]
    simpa only [zero_add,id_eq,one_mul] using (hasDerivAt_const (0 : ℝ) (lower i j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (dLower i j))
  · by_cases he : i = j
    · simp only [factorEntry,factorTangent,hlt,he,ite_false,ite_true]
      have h : HasDerivAt (fun t : ℝ => logDiag i+t*dl i) (dl i) 0 := by
        simpa only [zero_add,id_eq,one_mul] using (hasDerivAt_const (0 : ℝ) (logDiag i)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (dl i))
      subst j
      simpa using h.exp
    · simp only [factorEntry,factorTangent,hlt,he,ite_false]
      exact hasDerivAt_const _ _

theorem full_rank_path_derivative {d : Nat} (mu logDiag noise dm dl : Vec d)
    (lower dLower : Fin d → Fin d → ℝ) :
    HasDerivAt (fullRankPath mu logDiag noise dm dl lower dLower)
      (fun i => dm i+∑ j,factorTangent logDiag dl dLower i j*noise j) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have hm : HasDerivAt (fun t : ℝ => mu i+t*dm i) (dm i) 0 := by
    simpa only [zero_add,id_eq,one_mul] using (hasDerivAt_const (0 : ℝ) (mu i)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (dm i))
  have hs : HasDerivAt (fun t : ℝ => ∑ j,factorEntry (fun k => logDiag k+t*dl k)
      (fun k l => lower k l+t*dLower k l) i j*noise j)
      (∑ j,factorTangent logDiag dl dLower i j*noise j) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (factor_entry_derivative logDiag dl lower dLower i j).mul_const (noise j)
  exact hm.add hs

theorem full_rank_sample_derivative {d : Nat} (model : Model d) (mu logDiag noise dm dl grad : Vec d)
    (lower dLower : Fin d → Fin d → ℝ) (hg : GradientAt model (fullRankTheta mu logDiag noise lower) grad) :
    HasDerivAt (fun t : ℝ => fullRankSample model (fun i => mu i+t*dm i)
      (fun i => logDiag i+t*dl i) noise (fun i j => lower i j+t*dLower i j))
      ((∑ i,grad i*(dm i+∑ j,factorTangent logDiag dl dLower i j*noise j)) + ∑ i,dl i) 0 := by
  have ht := full_rank_path_derivative mu logDiag noise dm dl lower dLower
  have h0 : fullRankPath mu logDiag noise dm dl lower dLower 0 = fullRankTheta mu logDiag noise lower := by
    funext i; simp [fullRankPath,fullRankTheta,factorEntry]
  have hm := hg.1.hasFDerivAt
  rw [← h0] at hm
  have hcomp := hm.comp_hasDerivAt 0 ht
  rw [h0,hg.2] at hcomp
  have hs : HasDerivAt (fun t : ℝ => ∑ i,(logDiag i+t*dl i)) (∑ i,dl i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [zero_add,id_eq,one_mul] using (hasDerivAt_const (0 : ℝ) (logDiag i)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (dl i))
  exact hcomp.add hs

/-- A finite collection of noise draws: derivative and averaging commute
exactly. Interchanging differentiation with a Gaussian expectation is
not justified by this finite-sample theorem. -/
theorem sample_average_derivative {n : Nat} (f : Fin n → ℝ → ℝ) (df : Fin n → ℝ)
    (t : ℝ) (h : ∀ i, HasDerivAt (f i) (df i) t) :
    HasDerivAt (fun x => (∑ i,f i x)/(n : ℝ)) ((∑ i,df i)/(n : ℝ)) t := by
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).div_const _

end AxiomInfer.Variational

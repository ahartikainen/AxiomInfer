import AxiomInfer.MCMC.RMHMC.Symplectic
import AxiomInfer.MCMC.HMC.Kernel
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false
namespace AxiomInfer.RMHMC

open AxiomInfer.HMC MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Matrix

noncomputable def phaseBasis (d : Nat) : Module.Basis (Fin d ⊕ Fin d) ℝ (Phase (Vec d)) :=
  (Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d))

noncomputable def phaseMatrix {d : Nat} (D : Phase (Vec d) →L[ℝ] Phase (Vec d)) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  LinearMap.toMatrix (phaseBasis d) (phaseBasis d) D.toLinearMap

theorem phase_matrix_inl {d : Nat} (D : Phase (Vec d) →L[ℝ] Phase (Vec d))
    (i : Fin d) (j : Fin d ⊕ Fin d) : phaseMatrix D (.inl i) j = (D (phaseBasis d j)).1 i := by
  simp [phaseMatrix, phaseBasis, LinearMap.toMatrix_apply]

theorem phase_matrix_inr {d : Nat} (D : Phase (Vec d) →L[ℝ] Phase (Vec d))
    (i : Fin d) (j : Fin d ⊕ Fin d) : phaseMatrix D (.inr i) j = (D (phaseBasis d j)).2 i := by
  simp [phaseMatrix, phaseBasis, LinearMap.toMatrix_apply]

theorem phase_basis_omega {d : Nat} (i j : Fin d ⊕ Fin d) :
    Matrix.J (Fin d) ℝ i j = -omega (phaseBasis d i) (phaseBasis d j) := by
  cases i <;> cases j <;> simp [Matrix.J, Matrix.fromBlocks, phaseBasis, omega, dot, Pi.basisFun_apply,
    Pi.single_apply, Matrix.one_apply, eq_comm]

theorem phase_matrix_omega {d : Nat} (D : Phase (Vec d) →L[ℝ] Phase (Vec d))
    (i j : Fin d ⊕ Fin d) :
    ((phaseMatrix D)ᵀ * Matrix.J (Fin d) ℝ * phaseMatrix D) i j =
      -omega (D (phaseBasis d i)) (D (phaseBasis d j)) := by
  have hl (k : Fin d) : (Matrix.J (Fin d) ℝ * phaseMatrix D) (.inl k) j = -(phaseMatrix D (.inr k) j) := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  have hr (k : Fin d) : (Matrix.J (Fin d) ℝ * phaseMatrix D) (.inr k) j = phaseMatrix D (.inl k) j := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, hl, hr, phase_matrix_inl, phase_matrix_inr, mul_neg,
    Finset.sum_neg_distrib, omega, dot]
  rw [neg_sub, sub_eq_add_neg, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- In every finite dimension, the algebraic symplectic condition implies
 determinant exactly +1 (not merely a nonzero determinant). -/
theorem symplectic_det_one {d : Nat} (D : Phase (Vec d) →L[ℝ] Phase (Vec d)) (h : PreservesOmega D) : D.det = 1 := by
  have hm : phaseMatrix D ∈ Matrix.symplecticGroup (Fin d) ℝ := by
    apply SymplecticGroup.mem_iff'.2
    ext i j
    rw [phase_matrix_omega, h, phase_basis_omega]
  have hd := SymplecticGroup.det_eq_one hm
  unfold phaseMatrix at hd
  rw [LinearMap.det_toMatrix] at hd
  exact hd

/-- The actual generalized step is a bijection by exact implicit-root
 uniqueness. If its derivative satisfies the symplectic tangent equations,
 the change-of-variables theorem gives preservation of phase volume. -/
theorem generalized_preserves_volume {d : Nat} (o : ImplicitOps d) (eps : ℝ)
    (D : Phase (Vec d) → Phase (Vec d) →L[ℝ] Phase (Vec d))
    (hd : ∀ z, HasFDerivAt (generalizedStep o eps) (D z) z)
    (hs : ∀ z, PreservesOmega (D z)) :
    MeasurePreserving (generalizedStep o eps) ((volume : Measure (Vec d)).prod volume) ((volume : Measure (Vec d)).prod volume) := by
  let μ : Measure (Phase (Vec d)) := (volume : Measure (Vec d)).prod volume
  have hinj : Function.Injective (generalizedStep o eps) :=
    (show Function.LeftInverse (generalizedStep o (-eps)) (generalizedStep o eps) from generalized_inverse o eps).injective
  have hsurj : Function.Surjective (generalizedStep o eps) := by
    intro z
    exact ⟨generalizedStep o (-eps) z, by simpa using generalized_inverse o (-eps) z⟩
  have hc : Continuous (generalizedStep o eps) := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar μ (s := Set.univ)
    MeasurableSet.univ.nullMeasurableSet (fun z _ => (hd z).hasFDerivWithinAt) hinj.injOn
  have hdet : (fun z => ENNReal.ofReal |(D z).det|) = (1 : Phase (Vec d) → ℝ≥0∞) := by
    funext z
    simp [symplectic_det_one _ (hs z)]
  rw [hdet, Measure.restrict_univ, withDensity_one, Set.image_univ, hsurj.range_eq, Measure.restrict_univ] at hmap
  exact ⟨hc.measurable,hmap⟩

/-- Exact RMHMC Metropolis correction for the nonseparable Hamiltonian.
 This proves invariance of the JOINT law; a position-dependent normalized
 momentum refresh is a separate theorem. -/
noncomputable def riemannianPhaseKernel {d : Nat} (model : Model d) (metric : MetricOps d)
    (o : ImplicitOps d) (eps c : ℝ) (he : Measurable (energy model metric))
    (hp : Measurable (generalizedProposal o eps)) : Kernel (Phase (Vec d)) (Phase (Vec d)) :=
  Continuous.involutiveMH (boltzmannWeight (energy model metric) c) (boltzmann_measurable _ he c) _ hp

theorem riemannian_phase_invariant {d : Nat} (model : Model d) (metric : MetricOps d)
    (o : ImplicitOps d) (eps c : ℝ) (he : Measurable (energy model metric))
    (D : Phase (Vec d) → Phase (Vec d) →L[ℝ] Phase (Vec d))
    (hd : ∀ z, HasFDerivAt (generalizedStep o eps) (D z) z) (hs : ∀ z, PreservesOmega (D z))
    (even : ∀ q p, o.force q (-p) = o.force q p) (odd : ∀ q p, o.velocity q (-p) = -o.velocity q p) :
    let hp := (flip_preserves (volume : Measure (Vec d))).comp (generalized_preserves_volume o eps D hd hs)
    (riemannianPhaseKernel model metric o eps c he hp.measurable).Invariant
      (((volume : Measure (Vec d)).prod volume).withDensity (boltzmannWeight (energy model metric) c)) := by
  dsimp only
  apply Continuous.involutive_mh_invariant _ _ _ (boltzmann_finite _ _)
  · exact (flip_preserves (volume : Measure (Vec d))).comp (generalized_preserves_volume o eps D hd hs)
  · exact fun z => generalized_proposal_involutive o eps z even odd

end AxiomInfer.RMHMC

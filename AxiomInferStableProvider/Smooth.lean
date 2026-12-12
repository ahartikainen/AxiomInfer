import AxiomInfer.MCMC.RMHMC.LocalDifferential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Provider
open AxiomInfer.HMC AxiomInfer.RMHMC
open scoped BigOperators ContDiff

abbrev PhaseCovector (d : Nat) := Phase (Vec d) →L[ℝ] ℝ

noncomputable def positionCovector (d : Nat) : PhaseCovector d →L[ℝ] Vec d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ), (0 : Vec d))

noncomputable def momentumCovector (d : Nat) : PhaseCovector d →L[ℝ] Vec d :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ ((0 : Vec d), Pi.single i (1 : ℝ))

theorem position_covector_pairing {d : Nat} (L : PhaseCovector d) (x : Vec d) :
    dot x (positionCovector d L) = L (x,0) := by
  have hx : (∑ i : Fin d, x i • Pi.single i (1 : ℝ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  let P := L.comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec d))
  change dot x (positionCovector d L) = P x
  conv_rhs => rw [← hx,map_sum]
  simp [dot,positionCovector,P,map_smul,smul_eq_mul]

theorem momentum_covector_pairing {d : Nat} (L : PhaseCovector d) (x : Vec d) :
    dot x (momentumCovector d L) = L (0,x) := by
  have hx : (∑ i : Fin d, x i • Pi.single i (1 : ℝ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  let P := L.comp (ContinuousLinearMap.inr ℝ (Vec d) (Vec d))
  change dot x (momentumCovector d L) = P x
  conv_rhs => rw [← hx,map_sum]
  simp [dot,momentumCovector,P,map_smul,smul_eq_mul]

theorem phase_derivative_split {d : Nat} (L : PhaseToVec d) :
    blockDerivative (L.comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec d)))
      (L.comp (ContinuousLinearMap.inr ℝ (Vec d) (Vec d))) = L := by
  apply ContinuousLinearMap.ext
  intro x
  change L (x.1,0) + L (0,x.2) = L x
  rw [← map_add]
  congr 1
  simp

/-- A twice continuously differentiable scalar Hamiltonian supplies all
four strict derivative blocks. Their symmetry is derived from the second
Frechet derivative, not from four independently trusted AD callbacks. -/
noncomputable def smoothHamiltonianBlocks {d : Nat} (H : Phase (Vec d) → ℝ)
    (force velocity : Vec d → Vec d → Vec d) (hH : ContDiff ℝ 2 H)
    (hf : ∀ z : Phase (Vec d), force z.1 z.2 = positionCovector d (fderiv ℝ H z))
    (hv : ∀ z : Phase (Vec d), velocity z.1 z.2 = momentumCovector d (fderiv ℝ H z))
    (q r : Vec d) : LocalHamiltonianBlocks force velocity q r := by
  let D := fderiv ℝ (fderiv ℝ H) (q,r)
  let F := (positionCovector d).comp D
  let V := (momentumCovector d).comp D
  let P := ContinuousLinearMap.inl ℝ (Vec d) (Vec d)
  let M := ContinuousLinearMap.inr ℝ (Vec d) (Vec d)
  have hs : HasStrictFDerivAt (fderiv ℝ H) D (q,r) :=
    (hH.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt one_ne_zero
  have hsym : IsSymmSndFDerivAt ℝ H (q,r) :=
    hH.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hfe : (fun z : Phase (Vec d) => force z.1 z.2) = (positionCovector d) ∘ fderiv ℝ H := funext hf
  have hve : (fun z : Phase (Vec d) => velocity z.1 z.2) = (momentumCovector d) ∘ fderiv ℝ H := funext hv
  refine ⟨F.comp P,F.comp M,V.comp P,V.comp M,?_,?_,?_,?_,?_⟩
  · rw [phase_derivative_split,hfe]
    exact (positionCovector d).hasStrictFDerivAt.comp (q,r) hs
  · rw [phase_derivative_split,hve]
    exact (momentumCovector d).hasStrictFDerivAt.comp (q,r) hs
  · intro x y
    change dot x (positionCovector d (D (y,0))) = dot y (positionCovector d (D (x,0)))
    rw [position_covector_pairing,position_covector_pairing]
    exact hsym (y,0) (x,0)
  · intro x y
    change dot x (momentumCovector d (D (0,y))) = dot y (momentumCovector d (D (0,x)))
    rw [momentum_covector_pairing,momentum_covector_pairing]
    exact hsym (0,y) (0,x)
  · intro x y
    change dot x (positionCovector d (D (0,y))) = dot (momentumCovector d (D (x,0))) y
    rw [dot_comm (momentumCovector d (D (x,0))) y,position_covector_pairing,momentum_covector_pairing]
    exact hsym (0,y) (x,0)

theorem smooth_hamiltonian_blocks_exist {d : Nat} (H : Phase (Vec d) → ℝ)
    (force velocity : Vec d → Vec d → Vec d) (hH : ContDiff ℝ 2 H)
    (hf : ∀ z : Phase (Vec d), force z.1 z.2 = positionCovector d (fderiv ℝ H z))
    (hv : ∀ z : Phase (Vec d), velocity z.1 z.2 = momentumCovector d (fderiv ℝ H z))
    (q r : Vec d) : Nonempty (LocalHamiltonianBlocks force velocity q r) :=
  ⟨smoothHamiltonianBlocks H force velocity hH hf hv q r⟩

end AxiomInfer.Provider

import AxiomInfer.MCMC.RMHMC.SpectralNumericalDerivative

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.HMC
open scoped BigOperators

/-- Algebraic position derivative of the SoftAbs Hamiltonian, with the
metric inverse and each directional metric derivative supplied. The
Jacobi log-determinant and inverse-derivative identities have to hold for
this expression to be the derivative of an actual model energy. -/
noncomputable def denseForceFormula {d : Nat} (g : Vec d) (inv : DenseMat d)
    (D : Fin d → DenseMat d) (p : Vec d) : Vec d :=
  let v := inv.mulVec p
  fun i => -g i+(∑ j,(inv*D i) j j)/2-dot v ((D i).mulVec v)/2

def boxDenseForce {d : Nat} (bits : Nat) (g : BoxVec d) (inv : BoxMat d)
    (D : Fin d → BoxMat d) (p : BoxVec d) : BoxVec d × BoxVec d :=
  let v := matrixVector bits inv p
  let force : BoxVec d := fun i =>
    let trace := vectorSum bits d (fun j => boxMatMul bits inv (D i) j j)
    let quadratic := vectorDot bits v (matrixVector bits (D i) v)
    ((g i).neg.add (trace.mul (RatInterval.point (1/2)))).sub (quadratic.mul (RatInterval.point (1/2)))
  (force,v)

theorem box_dense_force_sound {d : Nat} (bits : Nat) (gb pb : BoxVec d) (ib : BoxMat d)
    (db : Fin d → BoxMat d) (g p : Vec d) (inv : DenseMat d) (D : Fin d → DenseMat d)
    (hg : boxContains gb g) (hp : boxContains pb p) (hi : matContains ib inv)
    (hd : ∀ i, matContains (db i) (D i)) :
    boxContains (boxDenseForce bits gb ib db pb).1 (denseForceFormula g inv D p) ∧
    boxContains (boxDenseForce bits gb ib db pb).2 (inv.mulVec p) := by
  have hv : boxContains (matrixVector bits ib pb) (inv.mulVec p) := matrix_vector_sound bits _ _ _ _ hi hp
  refine ⟨?_,hv⟩
  intro i
  have ht := vector_sum_sound bits d (fun j => boxMatMul bits ib (db i) j j) (fun j => (inv*D i) j j)
    (fun j => box_mat_mul_sound bits _ _ _ _ hi (hd i) j j)
  have hD : boxContains (matrixVector bits (db i) (matrixVector bits ib pb)) ((D i).mulVec (inv.mulVec p)) :=
    matrix_vector_sound bits _ _ _ _ (hd i) hv
  have hq := vector_dot_sound bits _ _ _ _ hv hD
  have hhalf : Contains (RatInterval.point (1/2)).real ((1: ℝ)/2) := by
    norm_num [RatInterval.point,RatInterval.real,Contains]
  have hres := rat_sub_sound _ _ _ _
    (rat_add_sound _ _ _ _ (rat_neg_sound _ _ (hg i)) (rat_mul_sound _ _ _ _ ht hhalf))
    (rat_mul_sound _ _ _ _ hq hhalf)
  convert hres using 1
  · rfl
  · unfold denseForceFormula dot
    ring

/-- Once the two genuine scalar derivative contracts have been proved
for a metric path, the Hamiltonian derivative is exactly this formula.
The contracts are hypotheses here, not claims about the eigensolver. -/
theorem dense_force_from_derivative_contract {d : Nat} (logp logdet kinetic : ℝ → ℝ)
    (t : ℝ) (g p : Vec d) (inv : DenseMat d) (D : Fin d → DenseMat d) (i : Fin d)
    (hl : HasDerivAt logp (g i) t)
    (hm : HasDerivAt logdet (∑ j,(inv*D i) j j) t)
    (hk : HasDerivAt kinetic (-dot (inv.mulVec p) ((D i).mulVec (inv.mulVec p))) t) :
    HasDerivAt (fun x => -logp x+logdet x/2+kinetic x/2) (denseForceFormula g inv D p i) t := by
  have h := (hl.neg.add (hm.div_const 2)).add (hk.div_const 2)
  convert h using 1
  unfold denseForceFormula
  ring

end AxiomInfer.RMHMC

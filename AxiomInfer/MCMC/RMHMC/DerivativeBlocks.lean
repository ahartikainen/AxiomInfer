import AxiomInfer.MCMC.RMHMC.Volume
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
namespace AxiomInfer.RMHMC

open AxiomInfer.HMC MeasureTheory

abbrev PhaseDerivative (d : Nat) := Phase (Vec d) →L[ℝ] Phase (Vec d)
abbrev PhaseToVec (d : Nat) := Phase (Vec d) →L[ℝ] Vec d
abbrev VecDerivative (d : Nat) := Vec d →L[ℝ] Vec d

noncomputable def blockDerivative {d : Nat} (A B : VecDerivative d) : PhaseToVec d :=
  A.comp (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) + B.comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec d))

/-- Hessian blocks of the actual force and velocity at a phase point.
 The mixed derivative symmetry and diagonal-block symmetry are explicit
 obligations for the Hamiltonian/AD provider. -/
structure HamiltonianBlocks {d : Nat} (o : ImplicitOps d) (q r : Vec d) where
  A : VecDerivative d
  B : VecDerivative d
  Bt : VecDerivative d
  C : VecDerivative d
  forceDerivative : HasFDerivAt (fun z : Phase (Vec d) => o.force z.1 z.2) (blockDerivative A B) (q,r)
  velocityDerivative : HasFDerivAt (fun z : Phase (Vec d) => o.velocity z.1 z.2) (blockDerivative Bt C) (q,r)
  symmetricA : SymmetricDerivative A
  symmetricC : SymmetricDerivative C
  mixed : MixedAdjoint B Bt

/-- Differentiate the actual implicit equations. The only differentiability
 assumptions about the solver are existence of the derivatives of the
 half momentum and full step. Tangent equations are derived, not supplied. -/
theorem generalized_step_symplectic {d : Nat} (o : ImplicitOps d) (eps : ℝ) (z : Phase (Vec d))
    (R : PhaseToVec d) (D : PhaseDerivative d)
    (hr : HasFDerivAt (fun x : Phase (Vec d) => o.kickRoot eps x.1 x.2) R z)
    (hd : HasFDerivAt (generalizedStep o eps) D z)
    (b : HamiltonianBlocks o z.1 (o.kickRoot eps z.1 z.2))
    (b' : HamiltonianBlocks o (generalizedStep o eps z).1 (o.kickRoot eps z.1 z.2)) : PreservesOmega D := by
  let F : PhaseToVec d := ContinuousLinearMap.fst ℝ (Vec d) (Vec d)
  let G : PhaseToVec d := ContinuousLinearMap.snd ℝ (Vec d) (Vec d)
  let Q : PhaseToVec d := F.comp D
  let P : PhaseToVec d := G.comp D
  have hf : HasFDerivAt (Prod.fst : Phase (Vec d) → Vec d) F z := hasFDerivAt_fst
  have hg : HasFDerivAt (Prod.snd : Phase (Vec d) → Vec d) G z := hasFDerivAt_snd
  have hQ : HasFDerivAt (fun x => (generalizedStep o eps x).1) Q z := hasFDerivAt_fst.comp z hd
  have hP : HasFDerivAt (fun x => (generalizedStep o eps x).2) P z := hasFDerivAt_snd.comp z hd
  have hpair := hf.prodMk hr
  have hpair' := hQ.prodMk hr
  have hforce := b.forceDerivative.comp z hpair
  have hvel := b.velocityDerivative.comp z hpair
  have hforce' := b'.forceDerivative.comp z hpair'
  have hvel' := b'.velocityDerivative.comp z hpair'
  have heq : (fun x : Phase (Vec d) => o.kickRoot eps x.1 x.2) =
      fun x => x.2 - (eps/2) • o.force x.1 (o.kickRoot eps x.1 x.2) := by
    funext x i
    exact o.kick_eq eps x.1 x.2 i
  have heqQ : (fun x : Phase (Vec d) => (generalizedStep o eps x).1) =
      fun x => x.1 + (eps/2) • (o.velocity x.1 (o.kickRoot eps x.1 x.2) +
        o.velocity (generalizedStep o eps x).1 (o.kickRoot eps x.1 x.2)) := by
    funext x i
    exact o.drift_eq eps x.1 (o.kickRoot eps x.1 x.2) i
  have heqP : (fun x : Phase (Vec d) => (generalizedStep o eps x).2) =
      fun x => o.kickRoot eps x.1 x.2 - (eps/2) • o.force (generalizedStep o eps x).1 (o.kickRoot eps x.1 x.2) := rfl
  have hR := (heq ▸ hr).unique (hg.sub (hforce.const_smul (eps/2)))
  have hQD := (heqQ ▸ hQ).unique (hf.add ((hvel.add hvel').const_smul (eps/2)))
  have hPD := (heqP ▸ hP).unique (hr.sub (hforce'.const_smul (eps/2)))
  apply generalized_derivative_symplectic (eps/2) b.A b.B b.Bt b.C b'.A b'.B b'.Bt b'.C
    b.symmetricA b'.symmetricA b.symmetricC b'.symmetricC b.mixed b'.mixed D
  intro u
  refine ⟨⟨u.1,u.2,R u,(D u).1,(D u).2,?_,?_,?_⟩, rfl, rfl⟩
  · have hh := DFunLike.congr_fun hR u
    change R u = u.2 - (eps/2) • (b.A u.1 + b.B (R u)) at hh
    exact (eq_sub_iff_add_eq.mp hh).symm
  · have hh := DFunLike.congr_fun hQD u
    change (D u).1 = u.1 + (eps/2) • ((b.Bt u.1 + b.C (R u)) +
      (b'.Bt (D u).1 + b'.C (R u))) at hh
    simpa only [add_assoc] using hh
  · have hh := DFunLike.congr_fun hPD u
    exact hh

end AxiomInfer.RMHMC

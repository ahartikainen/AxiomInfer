import AxiomInfer.MCMC.RMHMC.ImplicitChart
import AxiomInfer.MCMC.RMHMC.LocalImplicitStep
import AxiomInfer.MCMC.RMHMC.DerivativeBlocks

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC Filter
open scoped Topology

/-- Local Hamiltonian derivative data do not require globally unique
roots. Strict differentiability follows from continuously differentiable
force and velocity; Hessian symmetries are model-level obligations. -/
structure LocalHamiltonianBlocks {d : Nat} (force velocity : Vec d → Vec d → Vec d) (q r : Vec d) where
  A : VecDerivative d
  B : VecDerivative d
  Bt : VecDerivative d
  C : VecDerivative d
  forceDerivative : HasStrictFDerivAt (fun z : Phase (Vec d) => force z.1 z.2) (blockDerivative A B) (q,r)
  velocityDerivative : HasStrictFDerivAt (fun z : Phase (Vec d) => velocity z.1 z.2) (blockDerivative Bt C) (q,r)
  symmetricA : SymmetricDerivative A
  symmetricC : SymmetricDerivative C
  mixed : MixedAdjoint B Bt

/-- Local derivatives of the actual equations imply symplecticity.
The equations need only hold in a neighborhood of the selected root;
there is no global ImplicitOps or global uniqueness assumption. -/
theorem local_chart_symplectic {d : Nat} (force velocity : Vec d → Vec d → Vec d) (eps : ℝ)
    (z : Phase (Vec d)) (r : Phase (Vec d) → Vec d) (T : Phase (Vec d) → Phase (Vec d))
    (R : PhaseToVec d) (D : PhaseDerivative d)
    (hr : HasFDerivAt r R z) (hd : HasFDerivAt T D z)
    (b : LocalHamiltonianBlocks force velocity z.1 (r z))
    (b' : LocalHamiltonianBlocks force velocity (T z).1 (r z))
    (heq : r =ᶠ[𝓝 z] fun x => x.2 - (eps/2) • force x.1 (r x))
    (heqQ : (fun x => (T x).1) =ᶠ[𝓝 z] fun x => x.1 + (eps/2) •
      (velocity x.1 (r x) + velocity (T x).1 (r x)))
    (heqP : (fun x => (T x).2) =ᶠ[𝓝 z] fun x => r x - (eps/2) • force (T x).1 (r x)) :
    PreservesOmega D := by
  let F : PhaseToVec d := ContinuousLinearMap.fst ℝ (Vec d) (Vec d)
  let G : PhaseToVec d := ContinuousLinearMap.snd ℝ (Vec d) (Vec d)
  let Q : PhaseToVec d := F.comp D
  let P : PhaseToVec d := G.comp D
  have hf : HasFDerivAt (Prod.fst : Phase (Vec d) → Vec d) F z := hasFDerivAt_fst
  have hg : HasFDerivAt (Prod.snd : Phase (Vec d) → Vec d) G z := hasFDerivAt_snd
  have hQ : HasFDerivAt (fun x => (T x).1) Q z := hasFDerivAt_fst.comp z hd
  have hP : HasFDerivAt (fun x => (T x).2) P z := hasFDerivAt_snd.comp z hd
  have hpair := hf.prodMk hr
  have hpair' := hQ.prodMk hr
  have hforce := b.forceDerivative.hasFDerivAt.comp z hpair
  have hvel := b.velocityDerivative.hasFDerivAt.comp z hpair
  have hforce' := b'.forceDerivative.hasFDerivAt.comp z hpair'
  have hvel' := b'.velocityDerivative.hasFDerivAt.comp z hpair'
  have hR := hr.unique ((hg.sub (hforce.const_smul (eps/2))).congr_of_eventuallyEq heq)
  have hQD := hQ.unique ((hf.add ((hvel.add hvel').const_smul (eps/2))).congr_of_eventuallyEq heqQ)
  have hPD := hP.unique ((hr.sub (hforce'.const_smul (eps/2))).congr_of_eventuallyEq heqP)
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
  · exact DFunLike.congr_fun hPD u

abbrev RootParameters (d : Nat) := Phase (Vec d) × Vec d

/-- Strict derivative of the actual implicit momentum map in both the
parameters and the root variable. -/
theorem kick_family_derivative {d : Nat} (force velocity : Vec d → Vec d → Vec d)
    (eps : ℝ) (z : Phase (Vec d)) (r : Vec d)
    (b : LocalHamiltonianBlocks force velocity z.1 r) :
    ∃ K : RootParameters d →L[ℝ] Vec d,
      HasStrictFDerivAt (fun w : RootParameters d => kickMap force eps w.1.1 w.1.2 w.2) K (z,r) ∧
      K.comp (ContinuousLinearMap.inr ℝ (Phase (Vec d)) (Vec d)) = -(eps/2) • b.B := by
  let qL : RootParameters d →L[ℝ] Vec d := (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).comp (ContinuousLinearMap.fst ℝ (Phase (Vec d)) (Vec d))
  let pL : RootParameters d →L[ℝ] Vec d := (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)).comp (ContinuousLinearMap.fst ℝ (Phase (Vec d)) (Vec d))
  let rL : RootParameters d →L[ℝ] Vec d := ContinuousLinearMap.snd ℝ (Phase (Vec d)) (Vec d)
  have hq : HasStrictFDerivAt (fun w : RootParameters d => w.1.1) qL (z,r) := hasStrictFDerivAt_fst.comp _ hasStrictFDerivAt_fst
  have hp : HasStrictFDerivAt (fun w : RootParameters d => w.1.2) pL (z,r) := hasStrictFDerivAt_snd.comp _ hasStrictFDerivAt_fst
  have hr : HasStrictFDerivAt (fun w : RootParameters d => w.2) rL (z,r) := hasStrictFDerivAt_snd
  have hf := b.forceDerivative.comp (z,r) (hq.prodMk hr)
  let K := pL - (eps/2) • ((blockDerivative b.A b.B).comp (qL.prod rL))
  refine ⟨K,?_,?_⟩
  · exact hp.sub (hf.const_smul (eps/2))
  · ext v i
    simp [K,qL,pL,rL,blockDerivative,Pi.smul_apply,smul_eq_mul]

/-- Strict derivative of the actual implicit position map; its root
variable block is the velocity position derivative at the new point. -/
theorem drift_family_derivative {d : Nat} (force velocity : Vec d → Vec d → Vec d)
    (eps : ℝ) (q r Q : Vec d)
    (b : LocalHamiltonianBlocks force velocity q r) (b' : LocalHamiltonianBlocks force velocity Q r) :
    ∃ J : RootParameters d →L[ℝ] Vec d,
      HasStrictFDerivAt (fun w : RootParameters d => driftMap velocity eps w.1.1 w.1.2 w.2) J ((q,r),Q) ∧
      J.comp (ContinuousLinearMap.inr ℝ (Phase (Vec d)) (Vec d)) = (eps/2) • b'.Bt := by
  let qL : RootParameters d →L[ℝ] Vec d := (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).comp (ContinuousLinearMap.fst ℝ (Phase (Vec d)) (Vec d))
  let rL : RootParameters d →L[ℝ] Vec d := (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)).comp (ContinuousLinearMap.fst ℝ (Phase (Vec d)) (Vec d))
  let QL : RootParameters d →L[ℝ] Vec d := ContinuousLinearMap.snd ℝ (Phase (Vec d)) (Vec d)
  have hq : HasStrictFDerivAt (fun w : RootParameters d => w.1.1) qL ((q,r),Q) := hasStrictFDerivAt_fst.comp _ hasStrictFDerivAt_fst
  have hr : HasStrictFDerivAt (fun w : RootParameters d => w.1.2) rL ((q,r),Q) := hasStrictFDerivAt_snd.comp _ hasStrictFDerivAt_fst
  have hQ : HasStrictFDerivAt (fun w : RootParameters d => w.2) QL ((q,r),Q) := hasStrictFDerivAt_snd
  have hv := b.velocityDerivative.comp ((q,r),Q) (hq.prodMk hr)
  have hw := b'.velocityDerivative.comp ((q,r),Q) (hQ.prodMk hr)
  let J := qL + (eps/2) • ((blockDerivative b.Bt b.C).comp (qL.prod rL) + (blockDerivative b'.Bt b'.C).comp (QL.prod rL))
  refine ⟨J,?_,?_⟩
  · exact hq.add ((hv.add hw).const_smul (eps/2))
  · ext v i
    simp [J,qL,rL,QL,blockDerivative,Pi.smul_apply,smul_eq_mul]

/-- Local differentiable generalized-leapfrog chart derived from the two
actual implicit equations by the implicit function theorem. Only the
root-variable derivative norms need be less than one, as certified by
whole-domain contraction checks; global uniqueness is unnecessary. -/
theorem local_generalized_chart {d : Nat} (force velocity : Vec d → Vec d → Vec d)
    (eps : ℝ) (z : Phase (Vec d)) (s : LocalStep force velocity eps z)
    (b : LocalHamiltonianBlocks force velocity z.1 s.half)
    (b' : LocalHamiltonianBlocks force velocity s.position s.half)
    (hk : ‖(-(eps/2)) • b.B‖ < 1) (hd : ‖(eps/2) • b'.Bt‖ < 1) :
    ∃ (r : Phase (Vec d) → Vec d) (T : Phase (Vec d) → Phase (Vec d))
      (R : PhaseToVec d) (D : PhaseDerivative d),
      r z = s.half ∧ T z = s.output ∧ HasStrictFDerivAt r R z ∧ HasFDerivAt T D z ∧ PreservesOmega D ∧
      (∀ᶠ x in 𝓝 z, kickMap force eps x.1 x.2 (r x) = r x ∧
        driftMap velocity eps x.1 (r x) (T x).1 = (T x).1) ∧
      (∀ x, (T x).2 = r x - (eps/2) • force (T x).1 (r x)) ∧
      (∀ᶠ w in 𝓝 (z,s.half), kickMap force eps w.1.1 w.1.2 w.2 = w.2 ↔ r w.1 = w.2) := by
  obtain ⟨K,hK,hKB⟩ := kick_family_derivative force velocity eps z s.half b
  obtain ⟨J,hJ,hJB⟩ := drift_family_derivative force velocity eps z.1 s.half s.position b b'
  obtain ⟨r,R,hr0,hr,hrEq,hrUnique⟩ := local_fixed_point_chart
    (fun w : RootParameters d => kickMap force eps w.1.1 w.1.2 w.2) K z s.half hK s.kick (by rwa [hKB])
  obtain ⟨Q,L,hQ0,hQ,hQEq,_⟩ := local_fixed_point_chart
    (fun w : RootParameters d => driftMap velocity eps w.1.1 w.1.2 w.2) J (z.1,s.half) s.position hJ s.drift (by rwa [hJB])
  let t : Phase (Vec d) → Phase (Vec d) := fun x => (x.1,r x)
  have ht0 : t z = (z.1,s.half) := by simp [t,hr0]
  let TL := (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)).prod R
  have ht : HasStrictFDerivAt t TL z := hasStrictFDerivAt_fst.prodMk hr
  let q : Phase (Vec d) → Vec d := fun x => Q (t x)
  have hq0 : q z = s.position := by simp [q,ht0,hQ0]
  have hQ' : HasStrictFDerivAt Q L (t z) := by rwa [ht0]
  have hq : HasStrictFDerivAt q (L.comp TL) z := hQ'.comp z ht
  let T : Phase (Vec d) → Phase (Vec d) := fun x => (q x, r x - (eps/2) • force (q x) (r x))
  have hT0 : T z = s.output := by
    rw [show T z = (q z,r z - (eps/2) • force (q z) (r z)) from rfl,hq0,hr0]
    rfl
  have hf : HasStrictFDerivAt (fun x : Phase (Vec d) => force x.1 x.2) (blockDerivative b'.A b'.B) (q z,r z) := by
    rw [hq0,hr0]
    exact b'.forceDerivative
  have hforce := hf.comp z (hq.prodMk hr)
  have hT := hq.prodMk (hr.sub (hforce.const_smul (eps/2)))
  have hQe : ∀ᶠ x in 𝓝 z, driftMap velocity eps x.1 (r x) (q x) = q x := by
    have ht' : Tendsto t (𝓝 z) (𝓝 (z.1,s.half)) := by rw [← ht0]; exact ht.continuousAt
    exact ht'.eventually hQEq
  have hB : LocalHamiltonianBlocks force velocity z.1 (r z) := hr0.symm ▸ b
  have hB' : LocalHamiltonianBlocks force velocity (T z).1 (r z) := by
    rw [hT0,hr0]
    exact b'
  have heq : r =ᶠ[𝓝 z] fun x => x.2 - (eps/2) • force x.1 (r x) := by
    filter_upwards [hrEq] with x hx
    exact hx.symm
  have heqQ : (fun x => (T x).1) =ᶠ[𝓝 z] fun x => x.1 + (eps/2) •
      (velocity x.1 (r x) + velocity (T x).1 (r x)) := by
    filter_upwards [hQe] with x hx
    exact hx.symm
  refine ⟨r,T,R,_,hr0,hT0,hr,hT.hasFDerivAt,
    local_chart_symplectic force velocity eps z r T R _ hr.hasFDerivAt hT.hasFDerivAt hB hB' heq heqQ (Filter.Eventually.of_forall fun _ => rfl),?_,(fun _ => rfl),hrUnique⟩
  filter_upwards [hrEq,hQe] with x hx hy
  exact ⟨hx,hy⟩

end AxiomInfer.RMHMC

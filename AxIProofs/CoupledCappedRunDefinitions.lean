import AxIProofs.CoupledGuardedRunDefinitions
import AxIProofs.CoupledCappedLawDefinitions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability

/-- One complete model-derived position update with a fixed Gaussian tape.
`none` is unresolved. A certified exhausted tape returns the original
position without evaluating the trajectory or the energy. -/
def coupledCappedPositionBox {d : Nat} (c : CoupledDenseConfig d) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) (plan : FixedBranchPlan d) (O : Phase (BoxVec d) → Option Bool)
    (q : BoxVec d) (draws : Fin d → List (GaussianDraw RatInterval)) (u : RatInterval) : Option (BoxVec d) := do
  match ← coupledMomentumRefreshBox c.bits c.terms c.parts c.fuel c.alpha e q c.rotations draws with
  | none => some q
  | some p => (coupledGuardedTransitionBox c e eps n plan O (q,p) u).map Prod.fst

/-- The schedule changes only the numerical budget and the certified
representations of the same original state and draws. Alpha is fixed in
this API and the mathematical branch remains a separate contract. -/
structure CoupledCappedAttempt (d : Nat) where
  bits : Nat
  terms : Nat
  parts : Nat
  fuel : Nat
  rotations : List (Rotation d)
  plan : FixedBranchPlan d
  domain : Phase (BoxVec d) → Option Bool
  initial : BoxVec d
  draws : Fin d → List (GaussianDraw RatInterval)
  logUniform : RatInterval

def CoupledCappedAttempt.config {d : Nat} (a : CoupledCappedAttempt d) (alpha : ℚ) : CoupledDenseConfig d :=
  ⟨a.bits,a.terms,a.parts,a.fuel,alpha,a.rotations⟩

def CoupledCappedAttempt.run {d : Nat} (a : CoupledCappedAttempt d) (alpha : ℚ) (e : MultiPoly d)
    (eps : ℚ) (n : Nat) : Option (BoxVec d) :=
  coupledCappedPositionBox (a.config alpha) e eps n a.plan a.domain a.initial a.draws a.logUniform

def CoupledCappedAttempt.Sound {d k : Nat} (a : CoupledCappedAttempt d) (alpha : ℚ) (e : MultiPoly d)
    (eps : ℚ) (b : StableBranch (coupledDenseForce e (alpha : ℝ)) (coupledDenseVelocity e (alpha : ℝ)) (eps : ℝ))
    (q : Vec d) (rs : Fin d → Fin k → GaussianDraw ℝ) (u : ℝ) : Prop :=
  b.kickRegion = rootDomain a.plan.kick.domain ∧ b.driftRegion = rootDomain a.plan.drift.domain ∧
  BranchDomainOracle b.admitted a.domain ∧ boxContains a.initial q ∧
  (∀ i, List.Forall₂ GaussianDrawContains (a.draws i) (List.ofFn (rs i))) ∧ Contains a.logUniform.real (Real.log u)

def coupledCappedSearch {d : Nat} (alpha : ℚ) (e : MultiPoly d) (eps : ℚ) (n : Nat)
    (attempt : Nat → CoupledCappedAttempt d) (ps : List Nat) : Option (Nat × BoxVec d) :=
  ps.findSome? (fun p => ((attempt p).run alpha e eps n).map (fun q => (p,q)))

theorem coupled_capped_search_empty {d : Nat} (alpha : ℚ) (e : MultiPoly d) (eps : ℚ) (n : Nat)
    (attempt : Nat → CoupledCappedAttempt d) : coupledCappedSearch alpha e eps n attempt [] = none := by
  rfl

end AxiomInfer.RMHMC

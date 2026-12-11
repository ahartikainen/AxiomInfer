import AxiomInferRoundTripProvider

set_option autoImplicit false
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Provider AxiomInfer.RMHMC

private def point (x : ℚ) : BoxVec 1 := boxPoint (fun _ => x)
private def contains (r : RatInterval) (x : ℚ) : Bool := decide (r.lo ≤ x ∧ x ≤ r.hi)
private def flatEval (_ : BoxVec 1) : Option (RMDerivativeBox 1) :=
  some ⟨RatInterval.point 0,point 0,fun _ _ => RatInterval.point 0,fun _ _ _ => RatInterval.point 0⟩
private def flatGuess (_ : BoxMat 1) : RMSpectralGuess 1 := ⟨1,fun _ => 0,0⟩
private def flat : RMRootConfig 1 := ⟨12,16,16,32,1,flatEval,flatGuess⟩
private def a : Phase (BoxVec 1) := (point 0,point 2)
private def pair := rmAutomaticRoundTrip flat (1/2) [0,1] [0,1,2] 2 a
#guard (pair.map (fun p => contains (p.1.output.1 0) 1)) == some true
#guard (pair.map (fun p => contains (p.1.output.2 0) 2)) == some true
#guard (pair.map (fun p => contains (p.2.output.1 0) 0)) == some true
#guard (pair.map (fun p => contains (p.2.output.2 0) 2)) == some true
#guard (pair.map (fun p => reverseDomainCheck p.1.half a.1 p.2.kickPlan p.2.driftPlan)) == some true
#guard (rmAutomaticRoundTrip flat (1/2) [] [0,1,2] 2 a).isNone
#guard (rmAutomaticRoundTrip flat (1/2) [0,1] [0] 2 a).isNone
#guard (rmAutomaticRoundTrip {flat with alpha := 0} (1/2) [1] [2] 2 a).isNone
-- Independently exercise the whole-region reverse check on fixed plans.
private def zeroPlan : RootPlan 1 := ⟨point 0,point 0,fun _ _ => RatInterval.point 0,0,1⟩
#guard reverseDomainCheck (point 0) (point 0) zeroPlan zeroPlan
#guard !(reverseDomainCheck (point 1) (point 0) zeroPlan zeroPlan)
#guard !(reverseDomainCheck (point 0) (point 1) zeroPlan zeroPlan)
#guard !(reverseDomainCheck (point 0) (point 0) {zeroPlan with contraction := 1} zeroPlan)
#guard !(reverseDomainCheck (point 0) (point 0) zeroPlan {zeroPlan with contraction := 1})
private def run := rmAutomaticMatchedRun flat (1/2) [0,1] [0,1,2] 2 3 a
#guard (run.map (fun r => r.steps.length)) == some 3
#guard (run.map (fun r => contains (r.output.1 0) 3)) == some true
#guard (run.map (fun r => contains (r.output.2 0) 2)) == some true
#guard (rmAutomaticMatchedRun flat (1/2) [] [] 0 0 a).map (fun r => r.steps.length) == some 0
#guard (rmAutomaticMatchedRun flat (1/2) [] [] 0 1 a).isNone
-- Zero time still checks the certificates for every nonempty step.
#guard ((rmAutomaticMatchedRun flat 0 [0,1] [0,1] 2 1 a).map
  (fun r => contains (r.output.1 0) 0 && contains (r.output.2 0) 2)) == some true
-- Fail once the trajectory reaches q > 1, but not on earlier valid boxes.
private def boundedEval (q : BoxVec 1) : Option (RMDerivativeBox 1) :=
  if 1 < (q 0).lo then none else flatEval q
#guard (rmAutomaticMatchedRun {flat with evaluate := boundedEval} (1/2) [0,1] [0,1,2] 2 3 a).isNone
-- A successful forward solve must not mask a failed reverse solve.
-- Forward drift uses [-1,1]; reverse drift would need [0,2].
private def upperBoundEval (q : BoxVec 1) : Option (RMDerivativeBox 1) :=
  if 1 < (q 0).hi then none else flatEval q
private def upperBound := {flat with evaluate := upperBoundEval}
#guard (rmAutomaticStep upperBound (1/2) [0,1] [1] 2 a).isSome
#guard (rmAutomaticRoundTrip upperBound (1/2) [0,1] [1] 2 a).isNone
#guard (rmAutomaticMatchedRun upperBound (1/2) [0,1] [1] 2 1 a).isNone

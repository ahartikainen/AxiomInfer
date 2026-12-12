import AxiomInferCompletionProvider

set_option autoImplicit false
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Provider AxiomInfer.RMHMC AxiomInfer.Probability

private def point (x : ℚ) : BoxVec 1 := boxPoint (fun _ => x)
private def region (lo hi : ℚ) (h : lo ≤ hi) : BoxVec 1 := fun _ => ⟨lo,hi,h⟩
private def flatEval (_ : BoxVec 1) : Option (RMDerivativeBox 1) :=
  some ⟨RatInterval.point 0,point 0,fun _ _ => RatInterval.point 0,fun _ _ _ => RatInterval.point 0⟩
private def flatGuess (_ : BoxMat 1) : RMSpectralGuess 1 := ⟨1,fun _ => 0,0⟩
private def flat : RMRootConfig 1 := ⟨12,16,16,32,1,flatEval,flatGuess⟩
private def missing := {flat with evaluate := fun _ => none}
private def good : List (GaussianDraw RatInterval) := [⟨false,RatInterval.point (1/2),RatInterval.point (1/2)⟩]
private def exhausted : List (GaussianDraw RatInterval) := [⟨false,RatInterval.point 1,RatInterval.point 1⟩]
private def admission : Phase (BoxVec 1) := (region (-1) 1 (by decide),region (-1) 1 (by decide))
private def policy := initializeRMPolicy flat (1/2) 2 admission [(region (-2) 2 (by decide),region (-4) 4 (by decide))]
private def boundaryExit : Phase (BoxVec 1) := (point (3/4),point (3/4))
#guard policy.isSome
-- At the first step q' = 9/8: forward exit at length two and reverse exit at length one.
#guard (policy.bind fun p => policyBoxProbe (rmPolicyStepOracle flat p.eps [0,1] [0,1,2] 2)
  p.kick.domain p.drift.domain (classifyPhaseDomain p.admission) 2 boundaryExit).isNone
#guard (policy.bind fun p => rmCompletionProbe flat p [0,1] [0,1,2] 2 2 boundaryExit).map Option.isNone == some true
#guard (policy.bind fun p => rmCompletionProbe flat p [0,1] [0,1,2] 2 1 boundaryExit).map Option.isNone == some true
-- Certification failure is not an exclusion.
#guard (policy.bind fun p => rmCompletionProbe missing p [0,1] [0,1,2] 2 2 boundaryExit).isNone
#guard (policy.bind fun p => rmCompletionTransition flat p [0,1] [0,1,2] 2 2 boundaryExit (RatInterval.point (-1))).map
  (fun a => (a.1 0).lo) == some (3/4)
#guard (policy.bind fun p => providerCompletionBox missing p [] [] 0 1 (point 0) (fun _ => exhausted) (RatInterval.point (-1))).map
  (fun q => (q 0).lo) == some 0
#guard (policy.bind fun p => providerCompletionBox missing p [] [] 0 1 (point 0) (fun _ => good) (RatInterval.point (-1))).isNone
private def attempt (i : Nat) : RMPositionAttempt 1 :=
  ⟨if i = 0 then missing else flat,[0,1],[0,1,2],2,point 0,fun _ => good,RatInterval.point (-1)⟩
#guard (policy.bind fun p => providerCompletionSearch p 0 attempt [0]).isNone
#guard (policy.bind fun p => providerCompletionSearch p 0 attempt [0,1]).map Prod.fst == some 1

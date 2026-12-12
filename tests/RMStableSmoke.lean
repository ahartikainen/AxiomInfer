import AxiomInferStableProvider

set_option autoImplicit false
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Provider AxiomInfer.RMHMC

private def point (x : ℚ) : BoxVec 1 := boxPoint (fun _ => x)
private def region (lo hi : ℚ) (h : lo ≤ hi) : BoxVec 1 := fun _ => ⟨lo,hi,h⟩
private def a : Phase (BoxVec 1) := (point 0,point (1/2))
private def admission : Phase (BoxVec 1) := (region (-1) 1 (by decide),region (-1) 1 (by decide))
private def K := region (-2) 2 (by decide)
private def D := region (-4) 4 (by decide)
private def flatEval (_ : BoxVec 1) : Option (RMDerivativeBox 1) :=
  some ⟨RatInterval.point 0,point 0,fun _ _ => RatInterval.point 0,fun _ _ _ => RatInterval.point 0⟩
private def flatGuess (_ : BoxMat 1) : RMSpectralGuess 1 := ⟨1,fun _ => 0,0⟩
private def flat : RMRootConfig 1 := ⟨12,16,16,32,1,flatEval,flatGuess⟩
private def policy := initializeRMPolicy flat (1/2) 2 admission [(admission.2,D),(K,D)]
#guard policy.isSome
#guard policy.map (fun p => p.eps) == some (1/2)
#guard policy.map (fun p => (p.kick.domain 0).hi) == some 2
#guard (initializeRMPolicy flat (1/2) 2 admission []).isNone
#guard (initializeRMPolicy {flat with alpha := 0} (1/2) 2 admission [(K,D)]).isNone
#guard (initializeRMPolicy {flat with evaluate := fun _ => none} (1/2) 2 admission [(K,D)]).isNone
#guard classifyPhaseDomain admission a == some true
#guard classifyPhaseDomain admission (point 2,point 0) == some false
#guard classifyPhaseDomain admission (region 0 2 (by decide),point 0) == none
#guard (policy.bind fun p => rmUniformPolicyTransition flat p [0,1] [0,1,2] 2 1 a (RatInterval.point (-1))).isSome
#guard (policy.bind fun p => rmUniformPolicyTransition flat p [] [0,1,2] 2 1 a (RatInterval.point (-1))).isNone
#guard (policy.bind fun p => rmUniformPolicyTransition flat p [] [] 0 1 (point 2,point 0) (RatInterval.point (-1))).isSome

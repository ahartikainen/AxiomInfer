import AxiomInferGaussianProvider

set_option autoImplicit false
open AxiomInfer.Provider AxiomInfer.Numerics AxiomInfer.Probability AxiomInfer.HMC AxiomInfer.RMHMC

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
#guard (providerSeriesMomentumRefreshBox flat (point 0) (fun _ => good)).map Option.isSome == some true
#guard (providerSeriesMomentumRefreshBox missing (point 0) (fun _ => good)).isNone
#guard (providerSeriesMomentumRefreshBox missing (point 0) (fun _ => exhausted)).map Option.isNone == some true
#guard (policy.bind fun p => providerSeriesCompletionBox missing p [] [] 0 1 (point 0) (fun _ => exhausted) (RatInterval.point (1/2))).map
  (fun q => (q 0).lo) == some 0
#guard (policy.bind fun p => providerSeriesCompletionBox missing p [] [] 0 1 (point 0) (fun _ => good) (RatInterval.point (1/2))).isNone
#guard (policy.bind fun p => providerSeriesCompletionBox flat p [0,1] [0,1,2] 2 0 (point 0) (fun _ => good) (RatInterval.point 0)).isNone

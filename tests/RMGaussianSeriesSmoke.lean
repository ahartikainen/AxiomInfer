import AxiomInferGaussianProvider.Vector

set_option autoImplicit false
open AxiomInfer.Provider AxiomInfer.Numerics AxiomInfer.Probability

private def good : GaussianDraw RatInterval := ⟨false,RatInterval.point (1/2),RatInterval.point (1/2)⟩
private def bad : GaussianDraw RatInterval := ⟨false,RatInterval.point 1,RatInterval.point 1⟩
private def unresolved : GaussianDraw RatInterval := ⟨false,⟨0,1,by decide⟩,RatInterval.point (1/2)⟩
#guard (gaussianSeriesTrialBox 12 false good.proposalUniform good.acceptUniform).map Option.isSome == some true
#guard (gaussianSeriesTrialBox 12 true good.proposalUniform good.acceptUniform).map (fun a => a.map fun v => decide (v.hi < 0)) == some (some true)
#guard (gaussianSeriesTrialBox 12 false good.proposalUniform good.acceptUniform).map (fun a => a.map fun v => decide (v.lo > 69/100 ∧ v.hi < 70/100)) == some (some true)
#guard (gaussianSeriesTrialBox 12 false bad.proposalUniform bad.acceptUniform).map Option.isNone == some true
#guard (gaussianSeriesTrialBox 12 false unresolved.proposalUniform unresolved.acceptUniform).isNone
#guard (gaussianSeriesRunBox 12 []).map Option.isNone == some true
#guard (gaussianSeriesRunBox 12 [bad,bad]).map Option.isNone == some true
#guard (gaussianSeriesRunBox 12 [bad,good]).map Option.isSome == some true
#guard (gaussianSeriesRunBox 12 [unresolved,good]).isNone
#guard (gaussianSeriesRunBox 12 [good,unresolved]).map Option.isSome == some true
#guard (gaussianSeriesStandardBox (d := 0) 12 (fun _ => [])).map Option.isSome == some true
#guard (gaussianSeriesStandardBox (d := 2) 12 (fun _ => [bad])).map Option.isNone == some true
#guard (gaussianSeriesStandardBox (d := 2) 12 (fun _ => [good])).map Option.isSome == some true
#guard (gaussianSeriesStandardBox (d := 2) 12 (fun i => if i = 0 then [bad] else [unresolved])).isNone

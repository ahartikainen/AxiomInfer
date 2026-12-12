import AxiomInferConvergenceProvider.Joint
import AxiomInferConvergenceProvider.Log

open AxiomInfer.Provider AxiomInfer.Numerics

#guard (positionPrecisionSearch (fun p => if p = 3 then some (42 : Nat) else none) (List.range 3)).isNone
#guard (positionPrecisionSearch (fun p => if p = 3 then some (42 : Nat) else none) (List.range 4)) == some (3,42)
#guard (positionPrecisionSearch (fun p => if p = 3 then some (42 : Nat) else none) (List.range 10)) == some (3,42)
#guard (logSeriesInterval (RatInterval.point 0) 10).isNone
#guard (logSeriesInterval (RatInterval.point (-1)) 10).isNone
#guard (logSeriesInterval ⟨0,1,by norm_num⟩ 10).isNone
#guard ((logSeriesInterval (RatInterval.point 1) 10).map fun a => (a.lo,a.hi)) == some (0,0)
#guard (logSeriesError 2 10 < logSeriesError 2 2)
#guard (logSeriesError (1/2) 10 < logSeriesError (1/2) 2)
#guard (logSeriesInterval (RatInterval.point 2) 12).isSome
#guard (logSeriesInterval (RatInterval.point (1/2)) 12).isSome
#guard ((logSeriesInterval (RatInterval.point 2) 12).map fun a => decide (a.lo > 69/100 ∧ a.hi < 70/100)) == some true

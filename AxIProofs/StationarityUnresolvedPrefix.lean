import AxiomInfer.Optimization.StationarityRun
import AxIProofs.StationarityAppendBudget
set_option autoImplicit false
namespace AxiomInfer.Optimization

theorem stationarity_unresolved_prefix {d : Nat} (step : Nat → LBFGSState d → StepResult d)
    (xs ys : List (List Nat)) (s t : LBFGSState d) (h : runStationarity step xs s = .unresolved t) :
    runStationarity step (xs ++ ys) s = .unresolved t := by
  rw [stationarity_append_budget,h]

end AxiomInfer.Optimization

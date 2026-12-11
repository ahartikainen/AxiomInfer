import AxiomInfer.Optimization.StationarityRun
import AxIProofs.StationarityAppendBudget
set_option autoImplicit false
namespace AxiomInfer.Optimization

theorem stationarity_stationary_prefix {d : Nat} (step : Nat → LBFGSState d → StepResult d)
    (xs ys : List (List Nat)) (s t : LBFGSState d) (h : runStationarity step xs s = .stationary t) :
    runStationarity step (xs ++ ys) s = .stationary t := by
  rw [stationarity_append_budget,h]

end AxiomInfer.Optimization

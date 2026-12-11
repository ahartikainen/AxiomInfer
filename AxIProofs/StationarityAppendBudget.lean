import AxiomInfer.Optimization.StationarityRun
set_option autoImplicit false
namespace AxiomInfer.Optimization

theorem stationarity_append_budget {d : Nat} (step : Nat → LBFGSState d → StepResult d)
    (xs ys : List (List Nat)) (s : LBFGSState d) :
    runStationarity step (xs ++ ys) s =
      match runStationarity step xs s with
      | .stationary t => .stationary t
      | .unresolved t => .unresolved t
      | .exhausted t => runStationarity step ys t := by
  induction xs generalizing s with
  | nil => rfl
  | cons ps rest ih =>
    cases he : tryLBFGSPrecisions step s ps <;> simp [runStationarity,he,ih]

end AxiomInfer.Optimization

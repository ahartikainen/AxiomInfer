-- Diagnostic only: this instrumented runner is not a replacement for #guard.
-- It calls the same eager subroutines in the same order, but snapshots
-- intermediate states and reports wall-clock time to the actual stdout.
open AxiomInfer.VIReference

def traceLog (message : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn message
  out.flush

@[noinline] def tracePhase {α : Type} (label : String) (action : Unit → α) : IO α := do
  traceLog ("BEGIN " ++ label)
  let t ← IO.monoMsNow
  let result := action ()
  let elapsed := (← IO.monoMsNow) - t
  traceLog ("END " ++ label ++ " elapsed_ms=" ++ toString elapsed)
  pure result

-- Explicitly consume coordinates: returning a function is not itself proof
-- that its coordinates were evaluated. Keep snapshot costs visible.
def snapshotMF (s : MeanFieldState 1) : Array ℚ :=
  #[s.location 0, s.logScale 0]

def snapshotFR (s : FullRankState 2) : Array ℚ :=
  #[s.location 0, s.location 1, s.logDiagonal 0, s.logDiagonal 1,
    s.strictLower 0 0, s.strictLower 0 1, s.strictLower 1 0, s.strictLower 1 1]

def traceMF (s : MeanFieldState 1) (eta : ℚ) : IO (Option (MeanFieldState 1)) := do
  let some gs ← tracePhase "batch/gradient collection" (fun _ =>
    eagerGather (fun j => eagerMFGradient 18 12 1 s.location s.logScale (freeze (noiseMF j)) grad))
    | traceLog "REJECT batch"; return none
  let some mu ← tracePhase "location readout/update" (fun _ =>
    eagerUpdate 18 eta (1/65536) s.location (fun j => (gs j).1))
    | traceLog "REJECT location"; return none
  let some ls ← tracePhase "log-scale readout/update" (fun _ =>
    eagerUpdate 18 eta (1/65536) s.logScale (fun j => (gs j).2))
    | traceLog "REJECT log-scale"; return none
  return some ⟨mu,ls⟩

def traceFR (s : FullRankState 2) (eta : ℚ) : IO (Option (FullRankState 2)) := do
  let some gs ← tracePhase "batch/gradient collection" (fun _ =>
    eagerGather (fun j => eagerFRGradient 18 12 1 s.location s.logDiagonal s.strictLower (freeze (noiseFR j)) grad))
    | traceLog "REJECT batch"; return none
  let some mu ← tracePhase "location readout/update" (fun _ =>
    eagerUpdate 18 eta (1/65536) s.location (fun j => (gs j).location))
    | traceLog "REJECT location"; return none
  let some ls ← tracePhase "log-diagonal readout/update" (fun _ =>
    eagerUpdate 18 eta (1/65536) s.logDiagonal (fun j => (gs j).logDiagonal))
    | traceLog "REJECT log-diagonal"; return none
  let some low ← tracePhase "lower-factor readout/update" (fun _ =>
    eagerGather (fun i => eagerUpdate 18 eta (1/65536) (s.strictLower i) (fun j => (gs j).strictLower i)))
    | traceLog "REJECT lower-factor"; return none
  return some ⟨mu,ls,low⟩

def traceRun {S : Type} (step : S → ℚ → IO (Option S)) (snapshot : S → Array ℚ)
    (etas : List ℚ) (initial : S) : IO (Option S) := do
  let mut state := initial
  let mut k := 0
  let total := etas.length
  for eta in etas do
    k := k + 1
    traceLog (s!"ITERATION {k}/{total} eta={eta}")
    let before ← tracePhase "input snapshot" (fun _ => snapshot state)
    traceLog (s!"input={before.toList}")
    let some next ← step state eta | return none
    let after ← tracePhase "output snapshot" (fun _ => snapshot next)
    traceLog (s!"output={after.toList}")
    state := next
  return some state

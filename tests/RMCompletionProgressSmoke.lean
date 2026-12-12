import AxiomInferCompletionProvider.Progress

set_option autoImplicit false
open AxiomInfer.Provider AxiomInfer.HMC AxiomInfer.Numerics

#guard completionProbe (some (some 7)) (fun _ => true) == some (some 7)
#guard completionProbe (some (none : Option Nat)) (fun _ => false) == some none
#guard completionProbe (none : Option (Option Nat)) (fun _ => true) == some none
#guard completionProbe (none : Option (Option Nat)) (fun _ => false) == none
private def q : BoxVec 1 := boxPoint (fun _ => 1)
private def p : BoxVec 1 := boxPoint (fun _ => 2)
private def unresolved (_ : BoxVec 1) : Option (Phase (BoxVec 1)) := none
private def resolved (m : BoxVec 1) : Option (Phase (BoxVec 1)) := some (m,q)
#guard (completionPositionFinish q none resolved).isNone
#guard (completionPositionFinish q (some none) unresolved).map (fun x => (x 0).lo) == some 1
#guard (completionPositionFinish q (some (some p)) unresolved).isNone
#guard (completionPositionFinish q (some (some p)) resolved).map (fun x => (x 0).lo) == some 2
private def attempt (j : Nat) : Option Nat := if j ≥ 3 then some (j+1) else none
#guard positionPrecisionSearch attempt (List.range 3) == none
#guard positionPrecisionSearch attempt (List.range 4) == some (3,4)
#guard positionPrecisionSearch attempt (List.range 20) == some (3,4)

import AxIProvider

set_option autoImplicit false

open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Provider

private def start : Phase (BoxVec 1) := (boxPoint (fun _ => 1), boxPoint (fun _ => 0))
private def g : BoxVec 1 → Option (BoxVec 1) := fun a => some (boxScale (fun _ => -1/2) a)
private def v : BoxVec 1 → Option (BoxVec 1) := some
private def project (a : Phase (BoxVec 1)) : ℚ × ℚ × ℚ × ℚ :=
  ((a.1 0).lo, (a.1 0).hi, (a.2 0).lo, (a.2 0).hi)
private def noBox {d : Nat} (_ : BoxVec d) : Option (BoxVec d) := none

-- Exact dyadic scalar leapfrog, all interval endpoints retained.
#guard (partialIntegrate 8 g v 1 start).map project == some (1/2,1/2,-3/4,-3/4)
#guard (partialIntegrate 8 g v 2 start).map project == some (-1/2,-1/2,-3/4,-3/4)
-- All three failure positions, and no loss of zero-step semantics.
#guard (partialIntegrate 8 noBox v 1 start).isNone
#guard (partialIntegrate 8 g noBox 1 start).isNone
#guard (partialIntegrate 8 (fun a => if (a 0).lo = 1 then g a else none) v 1 start).isNone
#guard (partialIntegrate 8 noBox noBox 3 start).isNone
#guard (partialIntegrate 8 noBox noBox 0 start).map project == some (1,1,0,0)
-- Empty shapes must be valid; no phantom first coordinate or failure.
private def empty : Phase (BoxVec 0) := (boxPoint Fin.elim0, boxPoint Fin.elim0)
#guard (partialIntegrate 8 some some 3 empty).isSome
#guard (partialIntegrate 8 noBox noBox 0 empty).isSome
#guard (partialIntegrate 8 noBox some 1 empty).isNone

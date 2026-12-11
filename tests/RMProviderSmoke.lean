import AxIRMProvider

set_option autoImplicit false

open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Provider AxiomInfer.RMHMC

-- Constant zero-dimensional target, including determinant of the empty matrix.
private def empty : BoxVec 0 := boxPoint Fin.elim0
private def emptyEval (_ : BoxVec 0) : Option (RMDerivativeBox 0) :=
  some ⟨RatInterval.point 0,empty,Fin.elim0,Fin.elim0⟩
private def emptyGuess (_ : BoxMat 0) : RMSpectralGuess 0 := ⟨1,Fin.elim0,0⟩
#guard (rmPhaseBox 12 16 16 32 1 emptyEval emptyGuess empty empty).isSome
#guard (rmPhaseBox 12 16 16 32 0 emptyEval emptyGuess empty empty).isNone
#guard (rmPhaseBox 12 16 16 32 (-1) emptyEval emptyGuess empty empty).isNone
#guard (rmPhaseBox 12 16 16 32 1 (fun _ => none) emptyGuess empty empty).isNone

-- At zero curvature SoftAbs(0)=1/alpha. For alpha=1 and p=2,
-- the metric is identity and the exact kinetic energy is 2.
private def q1 : BoxVec 1 := boxPoint (fun _ => 0)
private def p1 : BoxVec 1 := boxPoint (fun _ => 2)
private def flatEval (_ : BoxVec 1) : Option (RMDerivativeBox 1) :=
  some ⟨RatInterval.point 0,q1,fun _ _ => RatInterval.point 0,fun _ _ _ => RatInterval.point 0⟩
private def flatGuess (_ : BoxMat 1) : RMSpectralGuess 1 := ⟨1,fun _ => 0,0⟩
private def badGuess (_ : BoxMat 1) : RMSpectralGuess 1 := ⟨0,fun _ => 0,0⟩
private def hasValue (r : RatInterval) (x : ℚ) : Bool := decide (r.lo ≤ x ∧ x ≤ r.hi)
private def flatResult := rmPhaseBox 12 16 16 32 1 flatEval flatGuess q1 p1
#guard flatResult.isSome
#guard (flatResult.map (fun r => hasValue (r.force 0) 0)) == some true
#guard (flatResult.map (fun r => hasValue (r.velocity 0) 2)) == some true
#guard (flatResult.map (fun r => hasValue r.logdet 0)) == some true
#guard (flatResult.map (fun r => hasValue r.energy 2)) == some true
#guard (rmPhaseBox 12 16 16 32 1 flatEval badGuess q1 p1).isNone

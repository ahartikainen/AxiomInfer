import AxIRootProvider

set_option autoImplicit false

open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Provider AxiomInfer.RMHMC

private def point (x : ℚ) : BoxVec 1 := boxPoint (fun _ => x)
private def constantOne (_ : BoxVec 1) : Option (BoxVec 1) := some (point 1)
private def zeroJ (_ : BoxVec 1) : Option (BoxMat 1) := some (fun _ _ => RatInterval.point 0)
private def unitJ (_ : BoxVec 1) : Option (BoxMat 1) := some (fun _ _ => RatInterval.point 1)
private def contains (r : RatInterval) (x : ℚ) : Bool := decide (r.lo ≤ x ∧ x ≤ r.hi)

#guard automaticContraction (d := 0) Fin.elim0 == 0
#guard automaticContraction (d := 2) (fun i j => RatInterval.point
  (if i = 0 then (if j = 0 then 1/4 else -1/8) else (if j = 0 then 0 else 1/2))) == 1/2
#guard (searchAutomaticRoot constantOne zeroJ 2 (point 0) []).isNone
#guard (searchAutomaticRoot constantOne zeroJ 2 (point 0) [-1,0]).isNone
#guard (searchAutomaticRoot constantOne unitJ 2 (point 0) [1,2]).isNone
#guard (searchAutomaticRoot constantOne (fun _ => none) 2 (point 0) [1,2]).isNone
private def searchResult := searchAutomaticRoot constantOne zeroJ 2 (point 0) [0,1]
#guard (searchResult.map (fun x => x.1.contraction)) == some 0
#guard (searchResult.map (fun x => (x.1.domain 0).lo)) == some (-1)
#guard (searchResult.map (fun x => contains (x.2 0) 1)) == some true

-- The first whole-box certificate succeeds, but a subsequent evaluation
-- fails on the narrowed point. A second radius must still be attempted.
private def retryImage (a : BoxVec 1) : Option (BoxVec 1) :=
  if (a 0).lo = -1 then some (point 1)
  else if (a 0).lo = 1 then none else some (point 0)
#guard ((searchAutomaticRoot retryImage zeroJ 2 (point 0) [1,2]).map
  (fun x => (x.1.domain 0).lo)) == some (-2)

-- Whole-model flat reference: alpha=1, metric identity, gradient zero.
private def flatEval (_ : BoxVec 1) : Option (RMDerivativeBox 1) :=
  some ⟨RatInterval.point 0,point 0,fun _ _ => RatInterval.point 0,fun _ _ _ => RatInterval.point 0⟩
private def flatGuess (_ : BoxMat 1) : RMSpectralGuess 1 := ⟨1,fun _ => 0,0⟩
private def flat : RMRootConfig 1 := ⟨12,16,16,32,1,flatEval,flatGuess⟩
private def step := rmAutomaticStep flat (1/2) [0,1] [0,1,2] 2 (point 0,point 2)
#guard (rmRootGeometry flat (point 0)).isSome
#guard (step.map (fun s => contains (s.half 0) 2)) == some true
#guard (step.map (fun s => contains (s.output.1 0) 1)) == some true
#guard (step.map (fun s => contains (s.output.2 0) 2)) == some true
#guard (step.map (fun s => s.kickPlan.contraction)) == some 0
#guard (step.map (fun s => s.driftPlan.contraction)) == some 0
#guard (rmAutomaticStep flat (1/2) [] [0,1] 2 (point 0,point 2)).isNone
#guard (rmAutomaticStep flat (1/2) [0,1] [0] 2 (point 0,point 2)).isNone
#guard (rmAutomaticStep { flat with alpha := 0 } (1/2) [1] [1] 2 (point 0,point 2)).isNone
#guard (rmAutomaticStep { flat with evaluate := fun _ => none } (1/2) [1] [1] 2 (point 0,point 2)).isNone

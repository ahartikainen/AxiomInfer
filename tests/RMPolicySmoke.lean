import AxiomInferPolicyProvider

set_option autoImplicit false
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Provider AxiomInfer.RMHMC

private def point (x : ℚ) : BoxVec 1 := boxPoint (fun _ => x)
private def region (lo hi : ℚ) (h : lo ≤ hi) : BoxVec 1 := fun _ => ⟨lo,hi,h⟩
private def a : Phase (BoxVec 1) := (point 0,point 2)
private def K := region (-3) 3 (by decide)
private def D := region (-3) 3 (by decide)
private def yesDomain (_ : Phase (BoxVec 1)) : Option Bool := some true
private def noDomain (_ : Phase (BoxVec 1)) : Option Bool := some false
private def unknown (_ : Phase (BoxVec 1)) : Option Bool := none
private def step (a : Phase (BoxVec 1)) : Option (BoxVec 1 × Phase (BoxVec 1)) :=
  some (a.2,(boxAdd 16 a.1 (boxScale (fun _ => (1/2 : ℚ)) a.2),a.2))
private def missing (_ : Phase (BoxVec 1)) : Option (BoxVec 1 × Phase (BoxVec 1)) := none
private def testEnergy (_ : Phase (BoxVec 1)) : Option RatInterval := some (RatInterval.point 0)
private def noEnergy (_ : Phase (BoxVec 1)) : Option RatInterval := none
private def logu := RatInterval.point (-1)
#guard (policyBoxStep step K D yesDomain a).isSome
#guard (policyBoxStep missing K D yesDomain a).isNone
#guard (policyBoxStep step (region 0 3 (by decide)) D yesDomain a).isNone
#guard (policyBoxStep step K (region 1 3 (by decide)) yesDomain a).isNone
#guard (policyBoxStep step (point 0) D yesDomain a).isNone
#guard (policyBoxStep step K (point 0) yesDomain a).isNone
#guard (policyBoxStep step K D unknown a).isNone
#guard (policyBoxStep step K D noDomain a).isNone
private def forwardOnly (a : Phase (BoxVec 1)) : Option Bool :=
  if 0 ≤ (a.2 0).lo then some true else some false
#guard (policyBoxStep step K D forwardOnly a).isNone
#guard (policyBoxRun step K D yesDomain 3 a).isSome
#guard (policyBoxRun step K D yesDomain 4 a).isNone
#guard (policyBoxProbe missing K D yesDomain 1 a).isNone
#guard (policyBoxProbe missing K D noDomain 1 a).map Option.isNone == some true
#guard (policyBoxProbe missing K D noDomain 0 a).map Option.isSome == some true
#guard (policyBoxTransition missing K D yesDomain testEnergy 1 a logu).isNone
#guard (policyBoxTransition missing K D noDomain noEnergy 1 a logu).isSome
#guard (policyBoxTransition step K D yesDomain noEnergy 1 a logu).isNone
#guard (policyBoxTransition step K D yesDomain testEnergy 1 a logu).map (fun r => (r.1 0).lo) == some 1
#guard (policyBoxTransition step K D yesDomain testEnergy 1 a logu).map (fun r => (r.2 0).lo) == some (-2)
-- A genuine rejection, an unresolved decision, and a missing endpoint
-- energy must be distinguishable on the very same proposal.
private def positionEnergy (a : Phase (BoxVec 1)) : Option RatInterval := some (a.1 0)
#guard (policyBoxTransition step K D yesDomain positionEnergy 1 a (RatInterval.point (-1/2))).map
  (fun r => (r.1 0).lo) == some 0
#guard (policyBoxTransition step K D yesDomain positionEnergy 1 a ⟨-2,0,by decide⟩).isNone
private def startEnergyOnly (a : Phase (BoxVec 1)) : Option RatInterval :=
  if (a.1 0).hi ≤ 0 then some (RatInterval.point 0) else none
#guard (policyBoxTransition step K D yesDomain startEnergyOnly 1 a logu).isNone
private def flatEval (_ : BoxVec 1) : Option (RMDerivativeBox 1) :=
  some ⟨RatInterval.point 0,point 0,fun _ _ => RatInterval.point 0,fun _ _ _ => RatInterval.point 0⟩
private def flatGuess (_ : BoxMat 1) : RMSpectralGuess 1 := ⟨1,fun _ => 0,0⟩
private def flat : RMRootConfig 1 := ⟨12,16,16,32,1,flatEval,flatGuess⟩
#guard (rmPolicyTransition flat (1/2) [0,1] [0,1,2] 2 1 K D yesDomain a logu).isSome
#guard (rmPolicyTransition flat (1/2) [] [0,1,2] 2 1 K D yesDomain a logu).isNone
#guard (rmPolicyTransition {flat with alpha := 0} (1/2) [0,1] [0,1,2] 2 1 K D yesDomain a logu).isNone
#guard (rmPolicyTransition {flat with alpha := 0} (1/2) [] [] 0 1 K D noDomain a logu).isSome

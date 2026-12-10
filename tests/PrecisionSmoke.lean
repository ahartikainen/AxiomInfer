import AxiomInfer

open AxiomInfer.Numerics AxiomInfer.Probability

-- Executable reference checks, independent from the general theorem statements.
#guard roundDown 4 ((-1 : ℚ)/3) == -6
#guard roundUp 4 ((-1 : ℚ)/3) == -5
#guard roundDown 4 ((1 : ℚ)/3) == 5
#guard roundUp 4 ((1 : ℚ)/3) == 6
#guard roundDown 4 ((-1 : ℚ)/2) == -8
#guard roundUp 4 ((-1 : ℚ)/2) == -8
#guard checkedSub64 Int64.minValue 1 == none
#guard checkedSub64 Int64.maxValue (-1) == none
#guard checkedSub64 Int64.minValue Int64.minValue == some 0
#guard checkedSub64 Int64.maxValue Int64.maxValue == some 0
#guard checkedSub64 (-1) Int64.minValue == some Int64.maxValue
#guard checkedSub64 0 Int64.minValue == none
#guard checkedSub64 0 Int64.maxValue == some (-Int64.maxValue)
#guard checkedSub64 (-1) Int64.maxValue == some Int64.minValue
#guard checkedSub64 (-2) Int64.maxValue == none
#guard narrow64 (-2^63 : Int) == some Int64.minValue
#guard narrow64 (2^63 : Int) == none

def point64 (x : Int64) : Grid64 := ⟨x, x, Int64.le_refl x⟩

#guard mh64 (point64 (-1)) (point64 0) (point64 1) == some .accept
#guard mh64 (point64 0) (point64 0) (point64 1) == some .reject
#guard mh64 ⟨-2,0,by decide⟩ (point64 0) (point64 1) == some .ambiguous
#guard mh64 (point64 (-1)) (point64 Int64.maxValue) (point64 Int64.minValue) == none
#guard mhWithFallback (point64 (-1)) (point64 Int64.maxValue) (point64 Int64.minValue) == .accept
#guard mhWithFallback (point64 (-1)) (point64 Int64.minValue) (point64 Int64.maxValue) == .reject
#guard firstDecisive (fun p => if p < 53 then .ambiguous else .accept) [24,53,113] == some (53,.accept)
#guard firstDecisive (fun _ => .ambiguous) [24,53,113] == none
#guard selectRank [0,2,0,3] 0 == some 1
#guard selectRank [0,2,0,3] 1 == some 1
#guard selectRank [0,2,0,3] 2 == some 3
#guard selectRank [0,2,0,3] 4 == some 3
#guard selectRank [0,2,0,3] 5 == none
#guard selectRank [0,0,0] 0 == none

open AxiomInfer.Execution

def ri (a b : ℚ) (h : a ≤ b) : RatInterval := ⟨a,b,h⟩
def endpoints (a : RatInterval) : ℚ × ℚ := (a.lo,a.hi)
def point (x : ℚ) : RatInterval := RatInterval.point x

#guard endpoints ((ri (-3) 2 (by decide)).mul (ri (-4) 5 (by decide))) == (-15,12)
#guard endpoints ((ri (-3) (-2) (by decide)).mul (ri (-4) (-1) (by decide))) == (2,12)
#guard endpoints ((ri 1 2 (by decide)).sub (ri (-1) 3 (by decide))) == (-2,3)
#guard ((ri 0 1 (by decide)).recipPositive).isNone
#guard ((ri 2 4 (by decide)).recipPositive).map endpoints == some (1/4,1/2)
#guard endpoints ((point (1/3)).regrid 4) == (5/16,6/16)
#guard (expEnclose 0 4 1).map endpoints == some (1,1)
#guard (expEnclose 1 0 1).isNone
#guard (expEnclose 5 4 1).isNone
#guard (expEnclose 1 12 1).any (fun a => a.lo < 2718282/1000000 && 2718281/1000000 < a.hi)
#guard nearestEven (1/2) == 0
#guard nearestEven (3/2) == 2
#guard nearestEven (-1/2) == 0
#guard nearestEven (-3/2) == -2
#guard nearestEven (-5/2) == -2
#guard (roundLocal .binary32 0 (3/2)).isNone == false
#guard (roundLocal .binary32 (-150) 0).isNone
#guard (roundLocal .binary64 972 0).isNone
#guard (roundLocal .binary128 0 (2^113 : ℚ)).isNone
#guard (roundLocal .binary32 (-149) (quantum (-149)/2)).map (fun v => v.mantissa) == some 0
#guard midpointIf (ri (-1) 1 (by decide)) (1/2) == none
#guard midpointIf (ri (-1) 1 (by decide)) 1 == some 0
#guard boundedRank 10 3 8 == some 2
#guard boundedRank 10 3 9 == none
#guard boundedRank 10 0 0 == none
#guard boundedRank 10 11 0 == none
#guard boundedRank64 (2^64) (UInt64.ofNat (2^64-1)) == some (2^64-1)
#guard boundedRank64 (2^64+1) (UInt64.ofNat (2^64-1)) == none
#guard (packPair 16 7 15).map UInt64.toNat == some 127
#guard (packPair 16 7 16).isNone
#guard (packPair 2 (2^63) 0).isNone

#guard AxiomInfer.NUTS.stopDecision (point (-1)) (point 1) == .stop
#guard AxiomInfer.NUTS.stopDecision (point 0) (point 1) == .continue
#guard AxiomInfer.NUTS.stopDecision (ri (-1) 1 (by decide)) (point 1) == .refine
#guard AxiomInfer.NUTS.mergeRank [0,2] [0,3] 2 == some 3
#guard AxiomInfer.NUTS.mergeRank [0,2] [0,3] 5 == none
#guard AxiomInfer.NUTS.mergeRank [0] [0,3] 0 == some 2
#guard (AxiomInfer.RMHMC.softAbsEnclose 2 0 5 1).map endpoints == some (1/2,1/2)
#guard (AxiomInfer.RMHMC.softAbsEnclose 0 1 5 2).isNone
#guard (AxiomInfer.RMHMC.softAbsEnclose 1 (1/100) 1 1).isNone
#guard (AxiomInfer.RMHMC.softAbsEnclose 1 1 12 2).map endpoints ==
  (AxiomInfer.RMHMC.softAbsEnclose 1 (-1) 12 2).map endpoints
#guard (AxiomInfer.RMHMC.rootEnclosure 2 (1/2) (point 1)).map endpoints == some (0,4)
#guard (AxiomInfer.RMHMC.rootEnclosure 2 1 (point 1)).isNone

#guard AxiomInfer.Optimization.certifiedArmijo (point 2) (point 1) (point (-2)) (1/2) 1
#guard !AxiomInfer.Optimization.certifiedArmijo (point 2) (ri 1 3 (by decide)) (point (-2)) (1/2) 1
#guard AxiomInfer.Optimization.backtrack 1 (1/2) 4 == [1,1/2,1/4,1/8]
#guard AxiomInfer.Optimization.searchArmijo (point 2) (point (-2)) (1/2)
  (fun t => if 1/2 < t then point 3 else point 1) [1,1/2,1/4] == some (1/2)

def pair1 : AxiomInfer.Optimization.Correction (Fin 1 → RatInterval) := ⟨fun _ => point 2,fun _ => point 4⟩
#guard (AxiomInfer.Optimization.boxLBFGS 8 (point 1) [pair1] (fun _ => point 6)).map
  (fun f => endpoints (f 0)) == some (3,3)
#guard (AxiomInfer.Optimization.boxLBFGS 8 (point 1)
  [⟨fun _ : Fin 1 => point 1,fun _ => point (-1)⟩] (fun _ => point 6)).isNone
#guard endpoints (AxiomInfer.Variational.boxMeanField 8 (fun _ : Fin 1 => point 1)
  (fun _ => point 2) (fun _ => point (-1)) 0) == (-1,-1)
#guard (AxiomInfer.Variational.boxMean 8 2 (fun i => point (i.val+1))).map endpoints == some (3/2,3/2)
#guard (AxiomInfer.Variational.boxMean 8 0 (fun _ => point 0)).isNone

#guard AxiomInfer.SMC.resampleBatch 10 [0,2,1] [0,1,2,3,4,5,6,7,8,9] ==
  [some 1,some 1,some 2,some 1,some 1,some 2,some 1,some 1,some 2,none]
#guard ((List.range 10).filter (fun w => AxiomInfer.SMC.resampleWord 10 [0,2,1] w == some 1)).length == 6
#guard (AxiomInfer.SMC.normalizedBox 8 (fun i : Fin 2 => point (i.val+1)) 1).map endpoints == some (2/3,2/3)
#guard (AxiomInfer.SMC.normalizedBox 8 (fun _ : Fin 2 => point 0) 0).isNone

open AxiomInfer.HMC

def q0 : Phase (BoxVec 1) := (fun _ => point 1,fun _ => point 0)
def g1 := boxScale (fun _ : Fin 1 => (-1/2 : ℚ))
def v1 := boxScale (fun _ : Fin 1 => (1 : ℚ))
def h1 (z : Phase (BoxVec 1)) : RatInterval :=
  (point (1/2)).mul (((z.1 0).mul (z.1 0)).add ((z.2 0).mul (z.2 0)))
#guard endpoints ((boxIntegrate 8 g1 v1 1 q0).1 0) == (1/2,1/2)
#guard endpoints ((boxIntegrate 8 g1 v1 1 q0).2 0) == (-3/4,-3/4)
#guard (boxTransition 8 1 g1 v1 h1 q0 (point (-1))).map (fun z => endpoints (z.2 0)) == some (3/4,3/4)
#guard (cachedBoxIntegrate 8 g1 v1 3 (initBoxCache g1 q0)).calls == 4

open AxiomInfer.Finite

def q2 : IntegerProposal 2 where
  mass := fun _ _ => 1
  total := 2
  positive := by decide
  row_sum := by intro x; simp [Fin.sum_univ_two]
def w2 (i : Fin 2) : Nat := if i=0 then 1 else 2
#guard integerStep w2 q2 0 1 (fun _ => 0) == some 1
#guard integerStep w2 q2 1 0 (fun _ => 1) == some 1
#guard integerStep w2 q2 1 0 (fun _ => 0) == some 0
#guard integerStep w2 q2 1 2 (fun _ => 0) == none
#guard integerAccept 0 7 0 == some false

-- Round 6: executable elementary, finite-format and algorithm contracts.
#guard (sqrtBracket (-1) 4).isNone
#guard (sqrtBracket 4 4).map endpoints == some (2,9/4)
#guard (sqrtBracket 2 16).any (fun b => b.lo*b.lo ≤ 2 && 2 ≤ b.hi*b.hi && b.width == 2/65536)
#guard (logBracket 0 8 1 4).isNone
#guard (logBracket 1 8 1 4).map endpoints == some (0,0)
#guard (logBracket 2 12 1 8).any (fun b => b.lo < 7/10 && 69/100 < b.hi && b.width ≤ 1/2)
#guard (logBracket 2 0 1 8).map endpoints == some (1/2,1)
#guard (logInterval (ri 0 1 (by decide)) 4 1 4).isNone
#guard (sqrtInterval (ri 1 4 (by decide)) 4).any (fun b => b.lo ≤ 1 && 2 ≤ b.hi)
#guard (exponentList .binary32).length == 254
#guard (exponentList .binary64).length == 2046
#guard (exponentList .binary128).length == 32766
#guard (latticeCandidate .binary32 (3/2) 0).mantissa == 2
#guard (latticeCandidate .binary32 (2^24) 0).mantissa == 2^24-1
#guard (roundFinite .binary32 1).map BinaryValue.value == some 1
#guard (roundFinite .binary32 (-1/3)).map BinaryValue.value == some (-11184811/33554432)
#guard (roundFinite .binary32 (quantum (-149)/2)).map BinaryValue.value == some 0
#guard (roundFinite .binary32 (maxFinite .binary32+1)).isNone

def quad1 : AxiomInfer.HMC.QuadraticConfig 1 :=
  ⟨fun _ => 1,fun _ => 1,1,by intro i; decide,by intro i; decide⟩
#guard (quadraticPointStep quad1 8 1 8 1 4 0 q0 (point (1/2))).map
  (fun z => (z.1 0,z.2 0)) == some (1/2,3/4)
#guard (quadraticPointStep quad1 8 0 8 1 4 0 q0 (point (1/2))).map
  (fun z => (z.1 0,z.2 0)) == some (1,0)
#guard (quadraticPointStep quad1 8 1 8 1 4 0 q0 (point 0)).isNone

#guard (AxiomInfer.NUTS.buildTree (fun n : Nat => n+1) 3 5).flatten == [5,6,7,8,9,10,11,12]
#guard (AxiomInfer.NUTS.buildTree (fun n : Nat => n+1) 3 5).first == 5
#guard (AxiomInfer.NUTS.buildTree (fun n : Nat => n+1) 3 5).last == 12
#guard AxiomInfer.NUTS.branchCheck (fun _ _ => .continue)
  (AxiomInfer.NUTS.buildTree (fun n : Nat => n+1) 3 5) == .continue
#guard AxiomInfer.NUTS.branchCheck (fun _ _ => .refine)
  (AxiomInfer.NUTS.buildTree (fun n : Nat => n+1) 3 5) == .refine
#guard (AxiomInfer.RMHMC.vectorRootBox (fun _ : Fin 1 => 2) (1/2) (fun _ => point 1)).map
  (fun b => endpoints (b 0)) == some (0,4)
#guard (AxiomInfer.RMHMC.vectorRootBox (fun _ : Fin 1 => 2) 1 (fun _ => point 1)).isNone

def squareEval (x : Fin 1 → ℚ) : RatInterval := point (x 0*x 0)
def squareGrad (x : Fin 1 → ℚ) : Fin 1 → RatInterval := fun i => point (2*x i)
def optState (x : ℚ) : AxiomInfer.Optimization.LBFGSState 1 := ⟨fun _ => x,[]⟩
#guard match AxiomInfer.Optimization.lbfgsStep 8 4 1 0 (1/2) [1,1/2,1/4]
  squareEval squareGrad (optState 1) with
  | .progress out => out.position 0 == 0 && out.history.length == 1
  | _ => false
#guard match AxiomInfer.Optimization.lbfgsStep 8 4 1 0 (1/2) [1,1/2]
  squareEval squareGrad (optState 0) with
  | .stationary => true
  | _ => false
#guard match AxiomInfer.Optimization.lbfgsStep 8 4 1 0 (1/2) []
  squareEval squareGrad (optState 1) with
  | .unresolved => true
  | _ => false

def pWeights (i : Fin 2) : Nat := if i=0 then 1 else 3
def pAnc := AxiomInfer.SMC.ancestorProposal pWeights (by decide)
def pMut : IntegerProposal 2 where
  mass := fun x y => if x=y then 2 else 0
  total := 2
  positive := by decide
  row_sum := by decide
#guard AxiomInfer.SMC.populationFactor pWeights == 2
#guard (AxiomInfer.SMC.particleBatch pAnc pMut (fun i => i) (fun i => i.val) (fun _ => 1)).map
  (fun f => (f 0,f 1)) == some (0,1)
#guard (AxiomInfer.SMC.particleBatch pAnc pMut (fun i => i) (fun _ => 4) (fun _ => 1)).isNone

#guard (AxiomInfer.Variational.meanFieldGradientBox 8 4 1 (fun _ : Fin 1 => 0) (fun _ => 0)
  (fun _ => point 3) (fun _ _ => point 2)).map
  (fun r => (endpoints (r.1 0),endpoints (r.2 0))) == some ((2,2),(7,7))
#guard endpoints (AxiomInfer.Variational.lowerGradientBox 8 (fun _ : Fin 2 => point 2)
  (fun _ => point 3) 1 0) == (6,6)
#guard endpoints (AxiomInfer.Variational.lowerGradientBox 8 (fun _ : Fin 2 => point 2)
  (fun _ => point 3) 0 1) == (0,0)
#guard endpoints (AxiomInfer.Variational.ascentBox 8 (1/2) (fun _ : Fin 1 => point 1)
  (fun _ => point 2) 0) == (2,2)

-- Round 7: exact rational proposals, actual joint SMC ranks, repeated
-- HMC readout, reroot certificates, convergence, schedule validation.
def rationalQ7 : AxiomInfer.Finite.RationalProposal 2 where
  mass := fun _ y => if y=0 then 1/3 else 2/3
  nonneg := by
    intro x y
    split <;> norm_num
  row_sum := by
    intro x
    rw [Fin.sum_univ_two]
    norm_num

def rationalW7 (i : Fin 2) : ℚ := if i=0 then 1/2 else 3/2
#guard AxiomInfer.Finite.commonDenominator rationalW7 == 4
#guard AxiomInfer.Finite.scaledNumerator rationalW7 0 == 2
#guard AxiomInfer.Finite.scaledNumerator rationalW7 1 == 6
#guard (AxiomInfer.Finite.rationalProposalInteger rationalQ7).total == 81
#guard (AxiomInfer.Finite.rationalProposalInteger rationalQ7).mass 0 1 == 54
#guard AxiomInfer.Finite.rationalMH rationalW7 rationalQ7 0 27 (fun _ => 0) == some 1
#guard (AxiomInfer.Finite.rationalMH rationalW7 rationalQ7 0 81 (fun _ => 0)).isNone

def stage7 : AxiomInfer.SMC.FiniteStage 2 := ⟨ pWeights,by decide,pMut ⟩
def state7 : AxiomInfer.SMC.ParticleState 2 2 := ⟨ fun i => i,1 ⟩
def ranks7 : AxiomInfer.SMC.ParticleRanks 2 := ⟨ fun i => i.val,fun _ => 1 ⟩
#guard (AxiomInfer.SMC.particleStage (by decide) stage7 state7 ranks7).map
  (fun s => (s.pop 0,s.pop 1,s.evidence)) == some (0,1,2)
#guard (AxiomInfer.SMC.runParticles (by decide) [(stage7,ranks7),(stage7,ranks7)] state7).map
  (fun s => (s.pop 0,s.pop 1,s.evidence)) == some (0,1,4)
#guard (AxiomInfer.SMC.runParticles (by decide) [(stage7,⟨ fun _ => 4,fun _ => 1 ⟩)] state7).isNone
#guard (AxiomInfer.SMC.jointPreimage pAnc pMut (fun i => i) (fun i => i)).card == 12

def draw7 : AxiomInfer.HMC.BoxDraw 1 := ⟨ fun _ => point 0,point (1/2) ⟩
#guard (AxiomInfer.HMC.quadraticRunReadout quad1 8 0 8 1 4 [draw7,draw7] q0.1 0).map
  (fun x => x 0) == some 1
#guard (AxiomInfer.HMC.quadraticRunReadout quad1 8 0 8 1 4 [⟨ fun _ => point 0,point 0 ⟩] q0.1 0).isNone
#guard (AxiomInfer.HMC.positionReadout (fun _ : Fin 1 => ri 0 2 (by decide)) (1/2)).isNone

#guard AxiomInfer.NUTS.rerootCheck (fun (_ : Fin 1) (_ : Fin 2) => true)
  (fun _ => (1 : ℚ)) (fun _ _ => 1)
#guard !AxiomInfer.NUTS.rerootCheck (fun (_ : Fin 1) (i : Fin 2) => i == 0)
  (fun _ => (1 : ℚ)) (fun _ _ => 1)
#guard !AxiomInfer.NUTS.rerootCheck (fun (_ : Fin 2) (_ : Fin 2) => true)
  (fun _ => (1 : ℚ)) (fun x t => if x=t then 1 else 0)

#guard AxiomInfer.Optimization.diagonalRun (1/2) (fun _ : Fin 1 => 1) (fun _ => 0) 3 (fun _ => 8) 0 == 1
#guard AxiomInfer.Optimization.diagonalAccuracy (1/2) (1/2) 1 (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 8) 3
#guard !AxiomInfer.Optimization.diagonalAccuracy (1/2) (1/2) (1/2) (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 8) 3

def swap7 (i : Fin 2) : Fin 2 := if i=0 then 1 else 0
#guard (validatedBatch swap7 swap7 (fun i => i == 1)
  (fun _ (s r : Nat) => some (s+r)) (fun i => i.val) (fun _ => 5)).map (fun x => (x 0,x 1)) == some (0,6)
#guard (validatedBatch (fun _ : Fin 2 => 0) swap7 (fun _ => true)
  (fun _ (s r : Nat) => some (s+r)) (fun i => i.val) (fun _ => 5)).isNone
#guard (validatedBatch swap7 swap7 (fun _ => true)
  (fun i (s r : Nat) => if i=0 then none else some (s+r)) (fun i => i.val) (fun _ => 5)).isNone
#guard checkedSub64 Int64.minValue (-1) == narrow64 (Int64.minValue.toInt+1)
#guard checkedSub64 Int64.maxValue (-1) == narrow64 (Int64.maxValue.toInt+1)
#guard AxiomInfer.Finite.checkedRationalMH rationalW7 rationalQ7 0 27 (fun _ => 0) == some 1
#guard (AxiomInfer.Finite.checkedRationalMH (fun _ => -1) rationalQ7 0 27 (fun _ => 0)).isNone
#guard (AxiomInfer.Finite.checkedRationalMH (fun _ => 0) rationalQ7 0 27 (fun _ => 0)).isNone

-- Round 8: conservative dyadic NUTS and RMHMC numerical trajectories.
def node8 (d k : Nat) : Bool := !(d == 1 && k == 1)
def check8 (d k : Nat) : Option Bool := some (node8 d k)
#guard AxiomInfer.NUTS.growDepth node8 0 3 == 1
#guard AxiomInfer.NUTS.growDepth node8 1 3 == 1
#guard AxiomInfer.NUTS.growDepth node8 2 3 == 0
#guard AxiomInfer.NUTS.growDepth node8 3 3 == 0
#guard AxiomInfer.NUTS.growDepth node8 4 3 == 2
#guard AxiomInfer.NUTS.growDepth node8 7 3 == 2
#guard AxiomInfer.NUTS.growDepth (fun _ _ => true) 4 3 == 3
#guard AxiomInfer.NUTS.growDepth (fun _ _ => false) 4 3 == 0
#guard AxiomInfer.NUTS.sameStopped node8 3 0 1
#guard !AxiomInfer.NUTS.sameStopped node8 3 0 2
#guard AxiomInfer.NUTS.sameStopped node8 3 4 7
#guard AxiomInfer.NUTS.stoppedSelect (D:=3) node8 (fun i => i.val+1) 0 0 == some 0
#guard AxiomInfer.NUTS.stoppedSelect (D:=3) node8 (fun i => i.val+1) 0 2 == some 1
#guard AxiomInfer.NUTS.stoppedSelect (D:=3) node8 (fun i => i.val+1) 1 3 == none
#guard AxiomInfer.NUTS.checkedGrow check8 0 3 == some 1
#guard AxiomInfer.NUTS.checkedGrow (fun _ _ => none) 0 3 == none
#guard AxiomInfer.NUTS.checkedGrow (fun d _ => if d == 1 then some false else none) 0 3 == some 0
#guard AxiomInfer.NUTS.checkedStoppedSelect (D:=3) check8 (fun i => i.val+1) 0 2 == some 1
#guard AxiomInfer.NUTS.checkedNode (point (-1)) (point 1) == some false
#guard AxiomInfer.NUTS.checkedNode (point 0) (point 1) == some true
#guard AxiomInfer.NUTS.checkedNode (ri (-1) 1 (by decide)) (point 1) == none

def boxImplicit8 : AxiomInfer.RMHMC.BoxImplicitOps 1 :=
  ⟨fun _ p => some p, fun q p => some (AxiomInfer.HMC.boxAdd 8 q p), fun _ _ => some (fun _ => point 0)⟩
def boxPhase8 : AxiomInfer.HMC.Phase (AxiomInfer.HMC.BoxVec 1) := (fun _ => point 1, fun _ => point 2)
#guard (AxiomInfer.RMHMC.boxGeneralizedStep 8 1 boxImplicit8 boxPhase8).map (fun z => (endpoints (z.1 0),endpoints (z.2 0))) == some ((3,3),(2,2))
#guard (AxiomInfer.RMHMC.boxGeneralizedRun 8 1 boxImplicit8 2 boxPhase8).map (fun z => (endpoints (z.1 0),endpoints (z.2 0))) == some ((5,5),(2,2))
#guard (AxiomInfer.RMHMC.boxGeneralizedStep 8 1 {boxImplicit8 with kick := fun _ _ => none} boxPhase8).isNone
#guard (AxiomInfer.RMHMC.boxGeneralizedStep 8 1 {boxImplicit8 with drift := fun _ _ => none} boxPhase8).isNone
#guard (AxiomInfer.RMHMC.boxGeneralizedStep 8 1 {boxImplicit8 with force := fun _ _ => none} boxPhase8).isNone
#guard (AxiomInfer.RMHMC.boxRiemannianTransition 8 2 1 boxImplicit8 (fun _ => point 0) boxPhase8 (point (-1))).map (fun z => (endpoints (z.1 0),endpoints (z.2 0))) == some ((5,5),(-2,-2))
#guard (AxiomInfer.RMHMC.boxRiemannianTransition 8 2 1 boxImplicit8 (fun _ => point 0) boxPhase8 (ri (-1) 1 (by decide))).isNone
#guard (AxiomInfer.RMHMC.boxRiemannianTransition 8 2 1 {boxImplicit8 with drift := fun _ _ => none} (fun _ => point 0) boxPhase8 (point (-1))).isNone

-- Round 9: unquantized real-weight selection and complete interval paths.
def weight9 (j : Nat) : RatInterval := point (if j=0 then 2 else if j=1 then 0 else 3)
#guard boxRealSelect 12 weight9 3 (point 0) == some 0
#guard boxRealSelect 12 weight9 3 (point (2/5)) == some 2
#guard boxRealSelect 12 weight9 3 (ri (39/100) (41/100) (by norm_num)) == none
#guard boxRealSelect 12 weight9 3 (point 1) == none
#guard boxRealSelect 12 (fun _ => point 0) 3 (point (1/2)) == none
#guard AxiomInfer.Finite.checkedFlux (point 2) (point 1) (point (1/4)) == some true
#guard AxiomInfer.Finite.checkedFlux (point 2) (point 1) (point (1/2)) == some false
#guard AxiomInfer.Finite.checkedFlux (point 0) (point 1) (point 0) == some false
#guard AxiomInfer.Finite.checkedFlux (point 2) (point 1) (ri (49/100) (51/100) (by norm_num)) == none
#guard AxiomInfer.Finite.boxRealMH 12 2 0 (fun i => point (if i=0 then 2 else 1))
  (fun _ _ => point (1/2)) (point (3/4)) (point (1/4)) == some 1
#guard AxiomInfer.Finite.boxRealMH 12 2 0 (fun i => point (if i=0 then 2 else 1))
  (fun _ _ => point (1/2)) (point (3/4)) (point (3/4)) == some 0
#guard (AxiomInfer.RMHMC.softAbsCoarseBox 2 (point 0)).map endpoints == some (1/2,1/2)
#guard (AxiomInfer.RMHMC.softAbsCoarseBox 2 (ri (-1/10) (1/10) (by norm_num))).map endpoints == some (2/5,3/5)
#guard (AxiomInfer.RMHMC.softAbsCoarseBox 0 (point 0)).isNone
#guard AxiomInfer.NUTS.boxStoppedRealSelect 12 3 0 check8 (fun j => some (point (j+1))) (point (3/4)) == some 1
#guard (AxiomInfer.NUTS.boxStoppedRealSelect 12 3 0 check8 (fun _ => none) (point (1/2))).isNone
#guard (AxiomInfer.NUTS.boxStoppedRealSelect 12 3 0 (fun _ _ => none) (fun _ => some (point 1)) (point (1/2))).isNone
#guard (AxiomInfer.NUTS.boxNutsStep 12 0 0 8 1 1 (fun _ _ => point 0) (fun _ _ => point 0)
  (fun _ _ => point 0) (fun _ => point 0) boxPhase8 (point (1/4))).map
  (fun z => (endpoints (z.1 0),endpoints (z.2 0))) == some ((1,1),(2,2))
#guard (AxiomInfer.NUTS.boxNutsStep 12 0 1 8 1 1 (fun _ _ => point 0) (fun _ _ => point 0)
  (fun _ _ => point 0) (fun _ => point 0) boxPhase8 (point (1/4))).isNone
#guard (AxiomInfer.HMC.boxLogRun 12 0 (fun _ _ => point 0) (fun _ _ => point 0) (fun _ => point 0)
  [⟨fun _ => point 2, point (-1)⟩,⟨fun _ => point 3,point (-1)⟩] (fun _ : Fin 1 => point 1)).map
  (fun a => endpoints (a 0)) == some (1,1)
#guard AxiomInfer.SMC.boxRealResample 12 3 weight9 [point 0,point (2/5),point 1] == [some 0,some 2,none]

-- Round 10: asymmetric MH, real extinction, Gaussian retries, dense metric
-- arithmetic, variational gradients and trust-region certificates.
#guard AxiomInfer.Continuous.boxDensityMH (point 2) (point 3) (point (3/4)) (point (1/4)) (point (1/4)) == some true
#guard AxiomInfer.Continuous.boxDensityMH (point 2) (point 3) (point (3/4)) (point (1/4)) (point (1/2)) == some false
#guard AxiomInfer.Continuous.boxDensityTransition 7 11 (point 2) (point 3) (point (3/4)) (point (1/4)) (point (1/4)) == some 11
#guard AxiomInfer.Continuous.boxDensityTransition 7 11 (point 2) (point 3) (point (3/4)) (point (1/4)) (point (1/2)) == some 7
#guard (AxiomInfer.Continuous.boxDensityTransition 7 11 (point 2) (point 3) (point (3/4)) (point (1/4)) (ri (2/5) (3/5) (by norm_num))).isNone
#guard AxiomInfer.SMC.weightStatus (point 0) == .extinct
#guard AxiomInfer.SMC.weightStatus (point (1/5)) == .positive
#guard AxiomInfer.SMC.weightStatus (ri 0 1 (by norm_num)) == .unresolved
#guard (gaussianTrialBox 0 1 0 false (point 1) (point 1)).map Option.isNone == some true
#guard (gaussianTrialBox 0 1 0 false (point (1/2)) (point (1/2))).map (Option.map endpoints) == some (some (1/2,1))
#guard (gaussianTrialBox 0 1 0 true (point (1/2)) (point (1/2))).map (Option.map endpoints) == some (some (-1,-1/2))
#guard (gaussianTrialBox 0 1 0 false (point 0) (point 1)).isNone
#guard (gaussianTrialBox 0 1 0 false (point 1) (ri (1/2) 1 (by norm_num))).isNone
#guard (gaussianRunBox 0 1 0 [⟨false,point 1,point 1⟩,⟨true,point (1/2),point (1/2)⟩]).map (Option.map endpoints) == some (some (-1,-1/2))
#guard (gaussianRunBox 0 1 0 [⟨false,point 1,ri (1/2) 1 (by norm_num)⟩,⟨true,point (1/2),point (1/2)⟩]).isNone
#guard (gaussianRunBox 0 1 0 [⟨false,point 1,point 1⟩]).map Option.isNone == some true
#guard (gaussianScaleBox (point (-1)) (point 2) 8).isNone
#guard (gaussianScaleBox (point 4) (point 2) 4).map endpoints == some (4,9/2)
#guard (AxiomInfer.Variational.gradientMeanReadout 8 2 (fun i => point (if i=0 then 1 else 3)) 0) == some 2
#guard (AxiomInfer.Variational.gradientMeanReadout 8 2 (fun _ => ri 0 2 (by norm_num)) (1/2)).isNone
#guard (AxiomInfer.Variational.factorBox (fun _ : Fin 2 => point 1) (fun _ _ => 3) 0 1).lo == 0
#guard (AxiomInfer.Variational.factorBox (fun _ : Fin 2 => point 1) (fun _ _ => 3) 1 0).lo == 3
#guard (AxiomInfer.RMHMC.denseMetricBox 8 4 2 0 1 (fun _ _ : Fin 1 => point 1) (fun _ => point 0) (fun _ => point 2)).map (fun v => endpoints (v.1 0)) == some (2,2)
#guard (AxiomInfer.RMHMC.denseMetricBox 8 4 2 0 0 (fun _ _ : Fin 1 => point 1) (fun _ => point 0) (fun _ => point 2)).isNone
#guard AxiomInfer.Optimization.cauchyScale 2 4 1 == 1/2
#guard AxiomInfer.Optimization.cauchyScale 2 4 (1/4) == 1/4
#guard AxiomInfer.Optimization.cauchyScale 2 (-1) 1 == 1
#guard AxiomInfer.Optimization.trustCertificate 1 (1/2) 1 (point 2) (point 5) (point 4) == true
#guard AxiomInfer.Optimization.trustCertificate 1 (1/2) 2 (point 2) (point 5) (point 4) == false
#guard AxiomInfer.Optimization.trustCertificate 1 (1/2) 1 (ri 0 2 (by norm_num)) (point 5) (point 4) == false
#guard AxiomInfer.Optimization.trustCertificate 1 (1/2) 1 (point 2) (point 5) (point (9/2)) == false

-- Round 11: joint Gaussian refresh and end-to-end fixed-length HMC.
open AxiomInfer.HMC

def acceptedTrial11 (negative : Bool) : List (GaussianDraw RatInterval) :=
  [⟨negative,point (1/2),point (1/2)⟩]
def exhaustedTrial11 : List (GaussianDraw RatInterval) := [⟨false,point 1,point 1⟩]
def uncertainTrial11 : List (GaussianDraw RatInterval) := [⟨false,point 1,ri (1/2) 1 (by norm_num)⟩]

#guard (gatherOptions (fun _ : Fin 0 => (none : Option Nat))).isSome
#guard (gatherOptions (fun i : Fin 2 => some i.val)).map (fun f => (f 0,f 1)) == some (0,1)
#guard (gatherOptions (fun i : Fin 2 => if i=0 then some 0 else (none : Option Nat))).isNone
#guard (scaledGaussianBox 0 1 0 (point 1) exhaustedTrial11).map Option.isNone == some true
#guard (scaledGaussianBox 0 1 0 (point 1) uncertainTrial11).isNone
#guard (scaledGaussianBox 0 1 0 (point (-1)) (acceptedTrial11 false)).isNone
#guard (momentumBox (d := 0) 0 1 0 (fun _ => point 1) (fun _ => [])).map Option.isSome == some true
#guard (momentumBox (d := 2) 0 1 0 (fun _ => point 1) (fun i => acceptedTrial11 (i=1))).map Option.isSome == some true
#guard (momentumBox (d := 2) 0 1 0 (fun _ => point 1) (fun i => if i=0 then exhaustedTrial11 else acceptedTrial11 true)).map Option.isNone == some true
#guard (momentumBox (d := 2) 0 1 0 (fun _ => point 1) (fun i => if i=0 then exhaustedTrial11 else uncertainTrial11)).isNone
#guard (generatedPositionBox (d := 1) 8 0 0 1 0 (fun _ _ => point 0) (fun _ _ => point 0) (fun _ => point 0)
  (fun _ => point 7) (fun _ => point 1) (fun _ => exhaustedTrial11) (point 0)).map (fun q => endpoints (q 0)) == some (7,7)
#guard (generatedPositionBox (d := 1) 8 0 0 1 0 (fun _ _ => point 0) (fun _ _ => point 0) (fun _ => point 0)
  (fun _ => point 7) (fun _ => point 1) (fun _ => uncertainTrial11) (point 1)).isNone
#guard (generatedPositionBox (d := 1) 8 0 0 1 0 (fun _ _ => point 0) (fun _ _ => point 0) (fun _ => point 0)
  (fun _ => point 7) (fun _ => point 1) (fun _ => acceptedTrial11 false) (point 0)).isNone
#guard (generatedPositionBox (d := 1) 8 0 0 1 0 (fun _ _ => point 0) (fun _ _ => point 0) (fun _ => point 0)
  (fun _ => point 7) (fun _ => point 1) (fun _ => acceptedTrial11 false) (point 1)).map (fun q => endpoints (q 0)) == some (7,7)

-- Round 12
namespace Round12Smoke
open AxiomInfer.RMHMC AxiomInfer.Numerics

def basis : RatMat 2 := Matrix.of fun i j => if i = j then 3/5 else if i = 0 then -4/5 else 4/5
def vals : Fin 2 → ℚ := fun i => if i = 0 then 2 else -3
def mat : RatMat 2 := basis * Matrix.diagonal vals * basis.transpose
#guard rationalSpectralCheck mat basis vals
#guard !(rationalSpectralCheck mat (1 : RatMat 2) vals)
#guard rationalSpectralCheck (2 • (1 : RatMat 2)) basis (fun _ => 2)
#guard !(rationalSpectralCheck mat basis (fun _ => 0))
#guard coarseSoftAbsDD.lo == -1
#guard coarseSoftAbsDD.hi == 1

def idBox : BoxMat 2 := fun i j => RatInterval.point (if i = j then 1 else 0)
def eBox : BoxMat 2 := fun i j => RatInterval.point (if i = j then 2 else -3)
#guard (boxSpectralDifferential 16 idBox (fun _ _ => RatInterval.point 1) eBox 0 1).lo == -3
#guard (boxSpectralDifferential 16 idBox (fun _ _ => RatInterval.point 1) eBox 1 1).hi == 2
#guard (boxSpectralDifferential 16 idBox (fun _ _ => coarseSoftAbsDD) eBox 0 1).lo == -3
#guard (boxSpectralDifferential 16 idBox (fun _ _ => coarseSoftAbsDD) eBox 0 1).hi == 3
end Round12Smoke

-- Round 13
namespace Round13Smoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC AxiomInfer.Probability

def domain : BoxVec 1 := fun _ => ⟨0,4,by norm_num⟩
def image : BoxVec 1 := fun _ => ⟨1,3,by norm_num⟩
def J : Fin 1 → Fin 1 → RatInterval := fun _ _ => RatInterval.point (1/2)
def affineBox (a : BoxVec 1) : Option (BoxVec 1) := some (fun i => ((a i).mul (RatInterval.point (1/2))).add (RatInterval.point 1))
def ends (a : RatInterval) : ℚ × ℚ := (a.lo,a.hi)
#guard localContractCheck domain image J (1/2)
#guard !(localContractCheck domain image J (1/4))
#guard !(localContractCheck domain image J 1)
#guard !(localContractCheck image domain J (1/2))
#guard (certifiedPicard domain image J (1/2) affineBox 2).map (fun x => ends (x 0)) == some (3/2,5/2)
#guard (certifiedPicard domain image J (1/4) affineBox 2).isNone
#guard (certifiedPicard domain image J (1/2) (fun _ => none) 1).isNone

def plan (x : ℚ) : RootPlan 1 := ⟨fun _ => RatInterval.point x,fun _ => RatInterval.point x,fun _ _ => RatInterval.point 0,0,1⟩
def zeroForce : BoxVec 1 → BoxVec 1 → Option (BoxVec 1) := fun _ _ => some (fun _ => RatInterval.point 0)
def velocity : BoxVec 1 → BoxVec 1 → Option (BoxVec 1) := fun _ p => some p
def init : Phase (BoxVec 1) := (fun _ => RatInterval.point 1,fun _ => RatInterval.point 2)
#guard (certifiedLocalStep 16 (1/2) zeroForce velocity (plan 2) (fun _ => plan 2) init).map (fun x => (ends (x.1 0),ends (x.2 0))) == some ((2,2),(2,2))
#guard (certifiedLocalStep 16 (1/2) zeroForce velocity {plan 2 with contraction := 1} (fun _ => plan 2) init).isNone
#guard (denseMomentumBox (d := 0) 8 0 1 0 (fun _ _ => RatInterval.point 1) (fun _ => RatInterval.point 1) (fun _ => [])).map Option.isSome == some true
#guard (denseMomentumBox (d := 1) 8 0 1 0 (fun _ _ => RatInterval.point 1) (fun _ => RatInterval.point 1) (fun _ => [])).map Option.isNone == some true
end Round13Smoke

-- Round 14
namespace Round14Smoke
open AxiomInfer.Optimization AxiomInfer.Numerics

def g : QPoint 1 := fun _ => -2
def h : QPoint 1 → QPoint 1 := fun x i => 2*x i
def nh : QPoint 1 → QPoint 1 := fun x i => -x i
#guard (cgRun 2 0 20 g h 3 (cgInit g)).state.step 0 == 1
#guard match cgRun 2 0 20 g h 3 (cgInit g) with | .converged _ => true | _ => false
#guard match cgRun 1 0 20 g nh 3 (cgInit g) with | .negativeCurvature _ => true | _ => false
#guard squaredNormQ (cgRun 1 0 20 g nh 3 (cgInit g)).state.step ≤ 1
#guard quadraticModel g nh (cgRun 1 0 20 g nh 3 (cgInit g)).state.step < 0
#guard match cgRun 0 0 20 g h 3 (cgInit g) with | .unresolved _ => true | _ => false
#guard match cgRun 2 0 20 g h 0 (cgInit g) with | .unresolved _ => true | _ => false
#guard (safeCauchyStep 2 2 g) 0 == 2/3
#guard squaredNormQ (safeCauchyStep 1 2 g) ≤ 1

def objective (x : QPoint 1) : RatInterval := RatInterval.point ((x 0-1)^2)
def gradient (x : QPoint 1) : IVec 1 := fun i => RatInterval.point (2*(x i-1))
def predicted (x s : QPoint 1) : RatInterval := RatInterval.point (-(2*(x 0-1)*s 0+(s 0)^2))
#guard match trustNewtonStep 16 20 4 2 0 (1/2) (1/8) 2 objective gradient predicted (fun _ => h) (fun _ => 0) with
  | .progress x => x 0 == 1
  | _ => false
#guard match trustNewtonStep 16 20 4 2 0 (1/2) (1/8) 2 objective gradient predicted (fun _ => h) (fun _ => 1) with
  | .stationary => true
  | _ => false
#guard match trustNewtonStep 16 20 4 2 0 (1/2) 100 2 objective gradient predicted (fun _ => h) (fun _ => 0) with
  | .unresolved => true
  | _ => false
end Round14Smoke

namespace Round15Smoke
open AxiomInfer.Variational AxiomInfer.Numerics
#guard (stochasticUpdate (d := 1) (n := 2) 16 (1/2) 0 (fun _ => 1) (fun j _ => RatInterval.point (if j = 0 then 1 else 3))).map (fun x => x 0) == some 2
#guard (stochasticUpdate (d := 1) (n := 1) 16 (1/2) 0 (fun _ => 1) (fun _ _ => {lo := 0, hi := 2, ordered := by norm_num})).isNone

def mf : MeanFieldState 1 := {location := fun _ => 0, logScale := fun _ => 0}
def fr : FullRankState 1 := {location := fun _ => 0, logDiagonal := fun _ => 0, strictLower := fun _ _ => 0}
def zeroGradient : Box 1 -> Box 1 := fun _ _ => RatInterval.point 0
#guard (meanFieldStep (n := 0) 16 8 1 (1/4) 1 mf (fun _ _ => RatInterval.point 0) zeroGradient).isNone
#guard (meanFieldStep (n := 1) 16 8 1 (1/4) 1 mf (fun _ _ => RatInterval.point 0) zeroGradient).map (fun s => (s.location 0,s.logScale 0)) == some (0,1/4)
#guard (fullRankStep (n := 1) 16 8 1 (1/4) 1 fr (fun _ _ => RatInterval.point 0) zeroGradient).map (fun s => (s.location 0,s.logDiagonal 0,s.strictLower 0 0)) == some (0,1/4,0)
#guard stochasticRun (fun (x : Nat) n => if n = 0 then none else some (x+n)) [1,2,3] 0 == some 6
#guard (stochasticRun (fun (x : Nat) n => if n = 0 then none else some (x+n)) [1,0,3] 0).isNone
end Round15Smoke


namespace Round16Smoke
open AxiomInfer.SMC AxiomInfer.Numerics

def ident : RealBoxStage 2 := { potential := fun i => RatInterval.point (if i = 0 then 1 else 2), mutation := fun i j => RatInterval.point (if i = j then 1 else 0) }
def initial : RealBoxPopulation 2 2 := { pop := id, evidence := RatInterval.point 1 }
def draws : Fin 2 -> RatInterval := fun i => RatInterval.point (if i = 0 then 0 else 1/2)
#guard (boxRealStage 16 ident initial draws).map (fun s => (s.pop 0,s.pop 1,s.evidence.lo,s.evidence.hi)) == some (0,1,3/2,3/2)
#guard (boxRealRun 16 [(ident,draws),(ident,draws)] initial).map (fun s => (s.evidence.lo,s.evidence.hi)) == some (9/4,9/4)
#guard (boxRealStage 16 {ident with potential := fun _ => RatInterval.point 0} initial draws).map (fun s => (s.pop 0,s.pop 1,s.evidence.lo)) == some (0,1,0)
#guard (boxRealStage 16 {ident with potential := fun _ => {lo := 0, hi := 1, ordered := by norm_num}} initial draws).isNone
#guard (boxFiniteSelect (d := 2) 16 (fun i => RatInterval.point (if i = 0 then 0 else 1)) (RatInterval.point 0)).map Fin.val == some 1
#guard (boxFiniteSelect (d := 2) 16 (fun _ => RatInterval.point 1) (RatInterval.point 1)).isNone
end Round16Smoke

namespace Round17Smoke
open AxiomInfer.RMHMC AxiomInfer.Numerics

def A : RatMat 2 := Matrix.of (fun i j => if i = j then 2 else 1)
def diag : RatMat 2 := Matrix.diagonal (fun i => if i = 0 then 1 else 2)
def s : Fin 2 -> Rat := fun i => if i = 0 then 1 else 2
#guard orthogonalCheck (rationalRotation (d := 2) 0 1 (1/2))
#guard offDiagonalScore A (spectralCandidate A [{i := 0,j := 1,t := 1/2}]).1 < offDiagonalScore A 1
#guard spectralResidualCheck (pointMatrix diag) 1 s 0
#guard !(spectralResidualCheck (pointMatrix A) 1 s 0)
#guard !(spectralResidualCheck (pointMatrix diag) 0 s 100)
#guard (approximateMetricBox 16 1 0 (pointMatrix diag) 1 s).isSome
#guard (approximateMetricBox 16 1 0 (pointMatrix A) 1 s).isNone
end Round17Smoke

namespace Round19Smoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC

def candidate : RootCandidate 1 := {domain := fun _ => {lo := -1,hi := 1,ordered := by norm_num}, contraction := 0, iterations := 2}
def B : BoxVec 1 -> Option (BoxVec 1) := fun _ => some (fun _ => RatInterval.point 0)
def J : BoxVec 1 -> Option (Fin 1 -> Fin 1 -> RatInterval) := fun _ => some (fun _ _ => RatInterval.point 0)
#guard (makeRootPlan B J candidate).isSome
#guard (makeRootPlan B J {candidate with contraction := 1}).isNone
#guard (searchRootPlan B J [{candidate with contraction := 1},candidate]).isSome
#guard (automaticRoot B J [candidate]).map (fun r => ((r.2 0).lo,(r.2 0).hi)) == some (0,0)
#guard (automaticRoot B J []).isNone
#guard boxSubset (fun _ : Fin 1 => RatInterval.point 0) candidate.domain
#guard !(boxSubset (fun _ : Fin 1 => RatInterval.point 2) candidate.domain)
end Round19Smoke

namespace Round20Smoke
open AxiomInfer.Optimization AxiomInfer.Numerics
#guard (gradientFallback (d := 1) 16 1 (1/2) (fun _ => RatInterval.point 2) (fun _ => 0)).map (fun x => x 0) == some (-1)
#guard (gradientFallback (d := 1) 16 1 2 (fun _ => RatInterval.point 2) (fun _ => 0)).isNone
#guard (gradientFallback (d := 1) 16 1 (1/2) (fun _ => RatInterval.point 0) (fun _ => 0)).isNone
#guard preferProgress (some 1) (some 2) == some 1
#guard preferProgress (none : Option Nat) (some 2) == some 2
#guard updateRadius (1/10) 10 (1/2) 2 (1/10) false == 1/10
#guard updateRadius (1/10) 10 (1/2) 2 10 true == 10
end Round20Smoke

namespace Round18ForceSmoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC

def bforce := boxDenseForce (d := 1) 16 (fun _ => RatInterval.point 1) (fun _ _ => RatInterval.point (1/2)) (fun _ _ _ => RatInterval.point 3) (fun _ => RatInterval.point 2)
#guard (bforce.1 0).lo == -7/4
#guard (bforce.1 0).hi == -7/4
#guard (bforce.2 0).lo == 1
end Round18ForceSmoke

namespace Round22MatrixSmoke
open AxiomInfer.RMHMC AxiomInfer.Numerics

def mat : RatMat 2 := Matrix.of fun i j => if i = j then (if i = 0 then 3 else 2) else 1
#guard (determinantBox 16 2 (pointMatrix mat)).lo == 5
#guard (determinantBox 16 2 (pointMatrix mat)).hi == 5
#guard (adjugateBox 16 (pointMatrix mat) 0 1).lo == -1
#guard (adjugateBox 16 (pointMatrix mat) 0 0).hi == 2
#guard (inverseLogdetBox 16 0 1 0 (pointMatrix (1 : RatMat 1))).isSome
#guard (inverseLogdetBox 16 0 1 0 (pointMatrix (0 : RatMat 1))).isNone
#guard matrixAbsBudget (pointMatrix mat) == 7
end Round22MatrixSmoke

namespace Round23OptSmoke
open AxiomInfer.Optimization AxiomInfer.Numerics

def cfg : AdaptiveConfig := {precision := 16, bits := 16, inner := 0, tol := 0, ratio := 1/2, rate := 1/32, smoothness := 1, rescueStep := 1/2, floor := 1/8, cap := 4, shrink := 1/2, grow := 2}
def init : AdaptiveState 1 := ⟨fun _ => 4,1⟩
def step := adaptiveStep cfg (fun x : QPoint 1 => RatInterval.point ((x 0)^2/2)) (fun x i => RatInterval.point (x i)) (fun _ _ => RatInterval.point 0) (fun _ v => v)
#guard match step init with | .progress s => s.point 0 == 2 && s.radius == 1/2 | _ => false
#guard (acceptedStates step 3 init).length == 3
#guard (adaptiveFinal step 3 init).point 0 == 1/2
#guard (adaptiveFinal step 3 init).radius == 1/8
#guard match step {init with point := fun _ => 0} with | .stationary => true | _ => false
end Round23OptSmoke

namespace Round24VISmoke
open AxiomInfer.Variational AxiomInfer.Numerics AxiomInfer.Probability

def accepted : List (GaussianDraw RatInterval) := [⟨false,RatInterval.point (1/2),RatInterval.point (1/2)⟩]
def exhausted : List (GaussianDraw RatInterval) := [⟨false,RatInterval.point 1,RatInterval.point 1⟩]
def uncertain : List (GaussianDraw RatInterval) := [⟨false,RatInterval.point 1,{lo := 1/2,hi := 1,ordered := by norm_num}⟩]
#guard (generatedBatchBox (n := 2) (d := 1) 0 1 0 (fun _ _ => accepted)).map Option.isSome == some true
#guard (generatedBatchBox (n := 2) (d := 1) 0 1 0 (fun j _ => if j = 0 then exhausted else accepted)).map Option.isNone == some true
#guard (generatedBatchBox (n := 2) (d := 1) 0 1 0 (fun j _ => if j = 0 then exhausted else uncertain)).isNone
#guard generatedADVIStep (n := 1) (d := 1) 0 1 0 (fun (s : Nat) _ => some (s+1)) 3 (fun _ _ => accepted) == some (some 4)
#guard generatedADVIStep (n := 1) (d := 1) 0 1 0 (fun (s : Nat) _ => some (s+1)) 3 (fun _ _ => exhausted) == some none
#guard (generatedADVIStep (n := 1) (d := 1) 0 1 0 (fun (_ : Nat) _ => none) 3 (fun _ _ => accepted)).isNone
end Round24VISmoke

namespace Round25SMCSmoke
open AxiomInfer.SMC AxiomInfer.Numerics

def w : Fin 2 → RatInterval := fun i => RatInterval.point (if i = 0 then 1 else 2)
def u : Fin 2 → RatInterval := fun i => RatInterval.point (if i = 0 then 0 else 1/2)
#guard (continuousStageBox 16 w u (fun j i => some (j.val+i.val))).map (Option.map (fun p => (p.1 0,p.1 1,p.2.lo,p.2.hi))) == some (some (0,2,3/2,3/2))
#guard (continuousStageBox 16 (fun _ => RatInterval.point 0) u (fun _ i => some i.val)).map Option.isNone == some true
#guard (continuousStageBox 16 (fun _ => {lo := 0,hi := 1,ordered := by norm_num}) u (fun _ i => some i.val)).isNone
#guard (continuousStageBox 16 w u (fun j i => if j = 1 then none else some i.val)).isNone
#guard (continuousStageBox 16 w (fun _ => RatInterval.point 1) (fun _ i => some i.val)).isNone
end Round25SMCSmoke

namespace Round28JacSmoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC

def ib : BoxMat 1 := fun _ _ => RatInterval.point (1/2)
def db : Fin 1 → BoxMat 1 := fun _ _ _ => RatInterval.point 3
def rb : BoxVec 1 := fun _ => RatInterval.point 2
#guard (boxKickJacobian 16 1 ib db rb 0 0).lo == 3/4
#guard (boxKickJacobian 16 1 ib db rb 0 0).hi == 3/4
#guard (boxDriftJacobian 16 1 ib db rb 0 0).lo == -3/4
#guard (boxDriftJacobian 16 1 ib db rb 0 0).hi == -3/4

def candidate : RootCandidate 1 := ⟨fun _ => {lo := -1,hi := 1,ordered := by norm_num},0,2⟩
def plans : AutomaticPlans 1 := ⟨fun _ _ => [candidate],fun _ _ => [candidate],fun _ _ _ => some (fun _ _ => RatInterval.point 0),fun _ _ _ => some (fun _ _ => RatInterval.point 0)⟩
def zeroOracle : BoxVec 1 → BoxVec 1 → Option (BoxVec 1) := fun _ _ => some (fun _ => RatInterval.point 0)
def input : BoxVec 1 := fun _ => RatInterval.point (1/2)
def ops := automaticImplicitOps 16 1 zeroOracle zeroOracle plans
#guard (ops.kick input input).map (fun r => ((r 0).lo,(r 0).hi)) == some (1/2,1/2)
#guard (ops.drift input input).map (fun r => ((r 0).lo,(r 0).hi)) == some (1/2,1/2)
#guard ((automaticImplicitOps 16 1 zeroOracle zeroOracle {plans with kickCandidates := fun _ _ => []}).kick input input).isNone
#guard ((automaticImplicitOps 16 1 zeroOracle zeroOracle {plans with driftJacobian := fun _ _ _ => none}).drift input input).isNone
end Round28JacSmoke

namespace Round29OptSmoke
open AxiomInfer.Optimization AxiomInfer.Numerics

def cfg : SafeguardedConfig := ⟨16,3,1,1/100,1/4,[],1/32,1,1/2⟩
def init : LBFGSState 1 := ⟨fun _ => 4,[]⟩
def eval (x : QPoint 1) := RatInterval.point (x 0*x 0/2)
def grad (x : QPoint 1) : IVec 1 := fun i => RatInterval.point (x i)
def wide : IVec 1 := fun _ => {lo := -4,hi := 4,ordered := by norm_num}
#guard match safeguardedLBFGS cfg eval grad init with | .progress t => t.position 0 == 2 && t.history.isEmpty | _ => false
#guard match safeguardedLBFGS cfg eval (fun _ => wide) init with | .unresolved => true | _ => false
#guard match safeguardedLBFGS cfg eval grad {init with position := fun _ => 0} with | .stationary => true | _ => false
#guard match tryLBFGSPrecisions (fun p s => safeguardedLBFGS {cfg with bits := p} eval (if p = 0 then fun _ => wide else grad) s) init [0,16] with | .progress t => t.position 0 == 2 | _ => false
#guard match tryLBFGSPrecisions (fun _ s => safeguardedLBFGS cfg eval (fun _ => wide) s) init [0,1] with | .unresolved => true | _ => false
#guard !(relativeDecrease (1/32) (grad init.position) (RatInterval.point 8) (RatInterval.point 8))
#guard (exactRescue 1 (1/2) (fun i : Fin 2 => RatInterval.point (if i = 0 then 1/1000000 else 0)) (fun _ => 0)).map (fun t => (t 0,t 1)) == some (-1/2000000,0)
#guard (exactRescue 1 2 (grad init.position) init.position).isNone
end Round29OptSmoke

namespace Round30GuardedSmoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC

def box (x : ℚ) : BoxVec 1 := fun _ => RatInterval.point x
def candidate : RootCandidate 1 := ⟨fun _ => {lo := -2, hi := 2, ordered := by norm_num},0,2⟩
def plans : FixedBranchPlan 1 := ⟨candidate,candidate⟩
def f : BoxVec 1 → BoxVec 1 → Option (BoxVec 1) := fun q _ => some q
def v : BoxVec 1 → BoxVec 1 → Option (BoxVec 1) := fun _ r => some r
def jac : BoxJacobian 1 := fun _ _ _ => some (fun _ _ => RatInterval.point 0)
def admitted : Phase (BoxVec 1) → Option Bool := fun _ => some true
def input : Phase (BoxVec 1) := (box (1/2),box (1/2))
def unpack (a : Phase (BoxVec 1)) := ((a.1 0).lo,(a.1 0).hi,(a.2 0).lo,(a.2 0).hi)
def energyQ (a : Phase (BoxVec 1)) : RatInterval := a.1 0
#guard (fixedBranchStep 16 1 f v jac jac plans input).map (fun r => ((r.1 0).lo,unpack r.2)) == some (1/4,(3/4,3/4,-1/8,-1/8))
#guard (reversibleBoxStep 16 1 f v jac jac plans admitted input).map unpack == some (3/4,3/4,-1/8,-1/8)
#guard (reversibleBoxRun 16 1 f v jac jac plans admitted 2 input).map unpack == some (1/4,1/4,-5/8,-5/8)
#guard (reversibleBoxStep 16 1 f v jac jac plans (fun _ => none) input).isNone
#guard (reversibleBoxStep 16 1 f v jac jac plans (fun a => some (decide ((a.1 0).hi ≤ 1/2))) input).isNone
#guard (reversibleBoxStep 16 1 f v (fun _ _ _ => none) jac plans admitted input).isNone
#guard (guardedBoxTransition 16 1 1 f v jac jac plans admitted energyQ input (RatInterval.point (-1))).map unpack == some (3/4,3/4,1/8,1/8)
#guard (guardedBoxTransition 16 1 1 f v jac jac plans admitted energyQ input (RatInterval.point 0)).map unpack == some (1/2,1/2,1/2,1/2)
#guard (guardedBoxTransition 16 1 1 f v jac jac plans admitted energyQ input {lo := -1,hi := 0,ordered := by norm_num}).isNone
#guard (guardedBoxTransition 16 1 1 f v jac jac plans (fun _ => some false) energyQ input (RatInterval.point (-1))).map unpack == some (1/2,1/2,1/2,1/2)
#guard (guardedBoxTransition 16 1 1 f v jac jac plans (fun _ => none) energyQ input (RatInterval.point (-1))).isNone
#guard (guardedBoxTransition 16 0 1 f v jac jac plans (fun _ => some false) energyQ input (RatInterval.point (-1))).map unpack == some (1/2,1/2,-1/2,-1/2)
end Round30GuardedSmoke

namespace Round30ExclusionSmoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC Round30GuardedSmoke

def restricted : Phase (BoxVec 1) → Option Bool := fun a =>
  if (a.1 0).hi ≤ 1/2 then some true else if 1/2 < (a.1 0).lo then some false else none
#guard guardExclusion 16 1 1 f v jac jac plans restricted input
#guard guardExclusion 16 2 1 f v jac jac plans restricted input
#guard !(guardExclusion 16 1 1 f v jac jac plans admitted input)
#guard !(guardExclusion 16 1 1 f v (fun _ _ _ => none) jac plans admitted input)
#guard !(guardExclusion 16 1 1 f v jac jac plans (fun _ => none) input)
#guard (guardedBoxWithExclusion 16 1 1 f v jac jac plans restricted energyQ input (RatInterval.point (-1))).map unpack == some (1/2,1/2,1/2,1/2)
#guard (guardedBoxWithExclusion 16 1 1 f v jac jac plans admitted energyQ input {lo := -1,hi := 0,ordered := by norm_num}).isNone
#guard boxesSeparated (box 1) (box 2)
#guard !(boxesSeparated (box 1) (box 1))
end Round30ExclusionSmoke

namespace Round30RefreshSmoke
open AxiomInfer.Probability AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC Round30GuardedSmoke

def exhausted : List (GaussianDraw RatInterval) := [⟨false,RatInterval.point 1,RatInterval.point 1⟩]
def uncertain : List (GaussianDraw RatInterval) := [⟨false,RatInterval.point 1,{lo := 1/2,hi := 1,ordered := by norm_num}⟩]
def identityBasis : Fin 1 → Fin 1 → RatInterval := fun _ _ => RatInterval.point 1
#guard (guardedGeneratedPositionBox 16 1 0 1 0 1 f v jac jac plans admitted energyQ (box (1/2)) identityBasis (box 1) (fun _ => exhausted) (RatInterval.point (-1))).map (fun q => (q 0).lo) == some (1/2)
#guard (guardedGeneratedPositionBox 16 1 0 1 0 1 f v jac jac plans admitted energyQ (box (1/2)) identityBasis (box 1) (fun _ => uncertain) (RatInterval.point (-1))).isNone
end Round30RefreshSmoke

namespace Round31BranchSmoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC

def box (lo hi : ℚ) (h : lo ≤ hi) : BoxVec 1 := fun _ => ⟨lo,hi,h⟩
def point (x : ℚ) : BoxVec 1 := fun _ => RatInterval.point x
def admitted : Phase (BoxVec 1) := (box (-1/4) (1/4) (by norm_num),box (-1/4) (1/4) (by norm_num))
def kick : RootCandidate 1 := ⟨box (-1) 1 (by norm_num),0,3⟩
def drift : RootCandidate 1 := ⟨box (-2) 2 (by norm_num),0,3⟩
def plans : FixedBranchPlan 1 := ⟨kick,drift⟩
def F : BoxVec 1 → BoxVec 1 → Option (BoxVec 1) := fun q _ => some q
def V : BoxVec 1 → BoxVec 1 → Option (BoxVec 1) := fun _ r => some r
def J : BoxJacobian 1 := fun _ _ _ => some (fun _ _ => RatInterval.point 0)
#guard (uniformRootPlans 16 (1/2) F V J J admitted plans).isSome
#guard (uniformRootPlans 16 (1/2) F V J J admitted ⟨⟨point 0,0,3⟩,drift⟩).isNone
#guard (uniformRootPlans 16 (1/2) F V (fun _ _ _ => none) J admitted plans).isNone
#guard (searchUniformBranch 16 (1/2) F V J J admitted [⟨⟨point 0,0,3⟩,drift⟩,plans]).map (fun c => (c.kick.domain 0).hi) == some 1
#guard (searchUniformBranch 16 (1/2) F V J J admitted []).isNone
#guard classifyPhaseDomain admitted (point 0,point 0) == some true
#guard classifyPhaseDomain admitted (point (1/4),point (-1/4)) == some true
#guard classifyPhaseDomain admitted (point 1,point 0) == some false
#guard (classifyPhaseDomain admitted (box (1/4) 1 (by norm_num),point 0)).isNone
#guard !(strictRootCheck ⟨point 0,point 0,fun _ _ => RatInterval.point 0,0,1⟩)
#guard !(strictRootCheck ⟨kick.domain,point 0,fun _ _ => RatInterval.point 0,1,1⟩)
#guard strictRootCheck ⟨kick.domain,point 0,fun _ _ => RatInterval.point 0,0,1⟩
end Round31BranchSmoke

namespace Round31ResidualSmoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC Round31BranchSmoke

def affine : BoxVec 1 → Option (BoxVec 1) := fun x => some (fun i => ((x i).mul (RatInterval.point (1/2))).add (RatInterval.point (1/4)))
def plan : RootPlan 1 := ⟨box (-2) 2 (by norm_num),box (-3/4) (5/4) (by norm_num),fun _ _ => RatInterval.point (1/2),1/2,2⟩
#guard (clampRootPoint plan.domain (fun _ => 3)) 0 == 2
#guard (clampRootPoint plan.domain (fun _ => -3)) 0 == -2
#guard (midpointRootRun affine plan.domain 2 (fun _ => 0)).map (fun x => x 0) == some (3/8)
#guard (residualRootRefine plan affine 2 (fun _ => 0)).map (fun x => ((x 0).lo,(x 0).hi)) == some (1/4,1/2)
#guard (residualRootRefine {plan with contraction := 1} affine 2 (fun _ => 0)).isNone
#guard (residualRootRefine plan (fun _ => none) 2 (fun _ => 0)).isNone
end Round31ResidualSmoke

namespace Round31ResolutionSmoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC
#guard firstResolved (fun n => if n ≥ 8 then some (n+1) else none) [2,4,8,16] == some (8,9)
#guard (firstResolved (fun _ => (none : Option Nat)) [2,4,8,16]).isNone
end Round31ResolutionSmoke

section Round32
open AxiomInfer.RMHMC AxiomInfer.SMC AxiomInfer.Numerics

private def r32point (x : ℚ) : RatInterval := RatInterval.point x
private def r32wide : RatInterval := ⟨-2,0,by decide⟩

#guard ratLogDecision (r32point (-2)) (r32point 0) (r32point 1) == .accept
#guard ratLogDecision (r32point (-1)) (r32point 0) (r32point 1) == .accept
#guard ratLogDecision (r32point (-1/2)) (r32point 0) (r32point 1) == .reject
#guard ratLogDecision r32wide (r32point 0) (r32point 1) == .ambiguous
#guard ratLogSearch (fun _ => r32wide) (fun _ => r32point 0) (fun _ => r32point 1) [0,1] == none
#guard ratLogSearch (fun k => if k = 0 then r32wide else r32point (-2)) (fun _ => r32point 0) (fun _ => r32point 1) [0,1,2] == some (1,true)
#guard ratLogSearch (fun k => if k = 0 then r32wide else r32point 0) (fun _ => r32point 0) (fun _ => r32point 1) [0,1,2] == some (1,false)

private def r32input (w : RatInterval) : ContinuousBoxInput Nat 2 :=
  ⟨fun _ _ => w,fun _ => r32point (1/4),fun a _ i => some (a i+1)⟩
private def r32initial : ContinuousBoxState Nat 2 := (fun i => i.val,r32point 1)
private def r32result (v : Option (Option (ContinuousBoxState Nat 2))) : Option (Option (Nat × Nat × ℚ × ℚ)) :=
  v.map (Option.map fun a => (a.1 0,a.1 1,a.2.lo,a.2.hi))

#guard r32result (continuousBoxRun 8 [] r32initial) == some (some (0,1,1,1))
#guard r32result (continuousBoxRun 8 [r32input (r32point 2)] r32initial) == some (some (1,1,2,2))
#guard r32result (continuousBoxRun 8 [r32input (r32point 2),r32input (r32point 3)] r32initial) == some (some (2,2,6,6))
#guard r32result (continuousBoxRun 8 [r32input (r32point 2),r32input (r32point 0)] r32initial) == some none
#guard r32result (continuousBoxRun 8 [r32input ⟨0,1,by decide⟩] r32initial) == none
#guard r32result (continuousBoxRun 8 [{r32input (r32point 1) with mutate := fun _ _ _ => none}] r32initial) == none
end Round32

section Round33Core
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.Probability AxiomInfer.SMC
private def r33phase (x : ℚ) : Phase (BoxVec 1) := (boxPoint (fun _ => x),boxPoint (fun _ => 0))
private def r33energy (x : Phase (BoxVec 1)) : RatInterval := x.1 0
private def r33probe := some (some (r33phase 1))
private def r33get (x : Option (Phase (BoxVec 1))) := x.map (fun x => (x.1 0).lo)
#guard r33get (ratGuardedFinish r33energy (r33phase 0) (RatInterval.point (-2)) r33probe) == some 1
#guard r33get (ratGuardedFinish r33energy (r33phase 0) (RatInterval.point (-1/2)) r33probe) == some 0
#guard (ratGuardedFinish r33energy (r33phase 0) ⟨-2,0,by decide⟩ r33probe).isNone
#guard r33get (ratGuardedFinish r33energy (r33phase 0) ⟨-2,0,by decide⟩ (some none)) == some 0
#guard (ratGuardedFinish r33energy (r33phase 0) (RatInterval.point (-2)) none).isNone
#guard (guardedPrecisionSearch (fun p => if p < 8 then none else some (r33phase 1)) [2,4,8,16]).map (fun r => (r.1,(r.2.1 0).lo)) == some (8,1)
#guard (guardedPrecisionSearch (fun _ => (none : Option (Phase (BoxVec 1)))) [2,4,8]).isNone
private def r33weights (i : Nat) : RatInterval := RatInterval.point (if i = 0 then 0 else if i = 1 then 1 else 3)
#guard boxRealSelect 8 r33weights 3 (RatInterval.point 0) == some 1
#guard boxRealSelect 8 r33weights 3 (RatInterval.point (1/8)) == some 1
#guard boxRealSelect 8 r33weights 3 (RatInterval.point (1/4)) == some 2
#guard boxRealSelect 8 r33weights 3 (RatInterval.point (7/8)) == some 2
#guard (boxRealSelect 8 r33weights 3 ⟨1/8,3/8,by norm_num⟩).isNone
#guard (boxRealSelect 8 r33weights 3 (RatInterval.point 1)).isNone
#guard (boxRealSelect 8 (fun _ => RatInterval.point 0) 3 (RatInterval.point (1/2))).isNone
end Round33Core

section Round33Stage
open AxiomInfer.Numerics AxiomInfer.SMC
private def r33stageWeights (i : Fin 2) : RatInterval := RatInterval.point (if i.val = 0 then 1 else 3)
private def r33stageDraw (i : Fin 2) : RatInterval := RatInterval.point (if i.val = 0 then 1/8 else 7/8)
private def r33stageResult (v : Option (Option ((Fin 2 → Nat) × RatInterval))) : Option (Option (Nat × Nat × ℚ × ℚ)) :=
  v.map (Option.map fun a => (a.1 0,a.1 1,a.2.lo,a.2.hi))
#guard r33stageResult (continuousStageBox 8 r33stageWeights r33stageDraw (fun j i => some (10*j.val+i.val))) == some (some (0,11,2,2))
#guard r33stageResult (continuousStageBox 8 (fun _ => RatInterval.point 0) r33stageDraw (fun j i => some (10*j.val+i.val))) == some none
#guard (continuousStageBox 8 (fun _ => ⟨0,1,by decide⟩) r33stageDraw (fun j i => some (10*j.val+i.val))).isNone
#guard (continuousStageBox 8 r33stageWeights r33stageDraw (fun j i => if j.val = 1 then none else some i.val)).isNone
#guard (continuousStageBox 8 r33stageWeights (fun _ => ⟨1/8,1/2,by norm_num⟩) (fun _ i => some i.val)).isNone
end Round33Stage

section Round34SMC
open AxiomInfer.Numerics AxiomInfer.SMC
private def r34pt (q : ℚ) : RatInterval := RatInterval.point q
private def r34input (w : RatInterval) : ContinuousBoxInput Nat 2 :=
  ⟨fun _ _ => w,fun j => r34pt (if j.val = 0 then 1/4 else 3/4),fun a _ i => some (a i+1)⟩
private def r34a : Nat → ContinuousBoxState Nat 2 := fun _ => (fun i => i.val,r34pt 1)
private def r34stage (p : Nat) : ContinuousBoxInput Nat 2 := r34input (if p < 8 then ⟨0,2,by decide⟩ else r34pt 2)
private def r34read (v : Option (Nat × Option (ContinuousBoxState Nat 2))) : Option (Nat × Option (Nat × Nat × ℚ × ℚ)) :=
  v.map (fun v => (v.1,v.2.map (fun a => (a.1 0,a.1 1,a.2.lo,a.2.hi))))
#guard r34read (continuousPrecisionRun [] r34a [1,2]) == some (1,some (0,1,1,1))
#guard (continuousPrecisionRun [] r34a []).isNone
#guard (continuousPrecisionRun [r34stage] r34a [2,4]).isNone
#guard r34read (continuousPrecisionRun [r34stage] r34a [2,4,8,16]) == some (8,some (1,2,2,2))
#guard r34read (continuousPrecisionRun [r34stage,fun _ => r34input (r34pt 3)] r34a [2,8]) == some (8,some (2,3,6,6))
#guard r34read (continuousPrecisionRun [r34stage,fun _ => r34input (r34pt 0)] r34a [2,8]) == some (8,none)
#guard (continuousPrecisionRun [fun _ => r34input ⟨0,1,by decide⟩] r34a [1,8,32]).isNone
#guard (continuousPrecisionRun [fun _ => {r34input (r34pt 2) with mutate := fun _ _ _ => none}] r34a [2,8]).isNone
#guard r34read (continuousPrecisionRun [fun _ => r34input (r34pt 0),fun _ => {r34input (r34pt 2) with mutate := fun _ _ _ => none}] r34a [8]) == some (8,none)
#guard (boxEvidence (none : Option (ContinuousBoxState Nat 2))).lo == 0
#guard (boxEvidence (some (r34a 8))).hi == 1
end Round34SMC

namespace Round35GuardedSmoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC

def box (x : ℚ) : BoxVec 1 := fun _ => RatInterval.point x
def candidate : RootCandidate 1 := ⟨fun _ => {lo := -2, hi := 2, ordered := by norm_num},0,2⟩
def plans : FixedBranchPlan 1 := ⟨candidate,candidate⟩
def f : BoxVec 1 → BoxVec 1 → Option (BoxVec 1) := fun q _ => some q
def v : BoxVec 1 → BoxVec 1 → Option (BoxVec 1) := fun _ r => some r
def jac : BoxJacobian 1 := fun _ _ _ => some (fun _ _ => RatInterval.point 0)
def admitted : Phase (BoxVec 1) → Option Bool := fun _ => some true
def restricted : Phase (BoxVec 1) → Option Bool := fun a =>
  if (a.1 0).hi ≤ 1/2 then some true else if 1/2 < (a.1 0).lo then some false else none
def input : Phase (BoxVec 1) := (box (1/2),box (1/2))
def unpack (a : Phase (BoxVec 1)) := ((a.1 0).lo,(a.1 0).hi,(a.2 0).lo,(a.2 0).hi)
def energyQ (a : Phase (BoxVec 1)) : RatInterval := a.1 0
def attempt (p : Nat) : GuardedAttempt 1 := ⟨f,v,jac,jac,plans,admitted,energyQ,input,
  if p < 8 then ⟨-1,0,by norm_num⟩ else RatInterval.point (-1)⟩
def readSearch (o : Option (Nat × Phase (BoxVec 1))) := o.map (fun x => (x.1,unpack x.2))
#guard (guardedProposalBox 16 1 1 f v jac jac plans admitted input).map (Option.map unpack) == some (some (3/4,3/4,1/8,1/8))
#guard (guardedProposalBox 16 2 1 f v jac jac plans admitted input).map (Option.map unpack) == some (some (1/4,1/4,5/8,5/8))
#guard (guardedProposalBox 16 1 1 f v jac jac plans restricted input).map (Option.map unpack) == some none
#guard (guardedProposalBox 16 1 1 f v (fun _ _ _ => none) jac plans admitted input).isNone
#guard (guardedProposalBox 16 1 1 f v jac jac plans (fun _ => none) input).isNone
#guard (ratGuardedTransition 16 1 1 f v jac jac plans admitted energyQ input (RatInterval.point (-1))).map unpack == some (3/4,3/4,1/8,1/8)
#guard (ratGuardedTransition 16 1 1 f v jac jac plans admitted energyQ input (RatInterval.point 0)).map unpack == some (1/2,1/2,1/2,1/2)
#guard (ratGuardedTransition 16 1 1 f v jac jac plans admitted energyQ input ⟨-1,0,by norm_num⟩).isNone
#guard (ratGuardedTransition 16 1 1 f v jac jac plans restricted energyQ input ⟨-1,0,by norm_num⟩).map unpack == some (1/2,1/2,1/2,1/2)
#guard readSearch (ratGuardedSearch 1 1 attempt [2,4,8,16]) == some (8,(3/4,3/4,1/8,1/8))
#guard (ratGuardedSearch 1 1 attempt [2,4]).isNone
#guard (ratGuardedSearch 1 1 attempt []).isNone
#guard readSearch (ratGuardedSearch 1 1 (fun p => {attempt p with domain := restricted}) [2,8]) == some (2,(1/2,1/2,1/2,1/2))
end Round35GuardedSmoke

namespace Round36StationaritySmoke
open AxiomInfer.Optimization AxiomInfer.Numerics

def cfg : SafeguardedConfig := ⟨16,3,1,1/100,1/4,[],1/32,1,1/2⟩
def init : LBFGSState 1 := ⟨fun _ => 4,[]⟩
def eval (x : QPoint 1) := RatInterval.point (x 0*x 0/2)
def grad (x : QPoint 1) : IVec 1 := fun i => RatInterval.point (x i)
def wide : IVec 1 := fun _ => ⟨-4,4,by norm_num⟩
def step (p : Nat) (s : LBFGSState 1) :=
  toleranceStep {cfg with bits := p} eval (if p = 0 then fun _ => wide else grad) s
def outcome (o : StationarityOutcome 1) : Nat × ℚ :=
  match o with
  | .stationary s => (0,s.position 0)
  | .unresolved s => (1,s.position 0)
  | .exhausted s => (2,s.position 0)
#guard progressGate 1 (fun _ : Fin 1 => RatInterval.point (3/4))
#guard progressGate 1 (fun _ : Fin 1 => RatInterval.point (-3/4))
#guard !(progressGate 1 (fun _ : Fin 1 => RatInterval.point (1/2)))
#guard !(progressGate 1 (fun _ : Fin 1 => RatInterval.point (-1/2)))
#guard !(progressGate 0 (fun _ : Fin 1 => RatInterval.point 4))
#guard outcome (runStationarity step [] init) == (2,4)
#guard outcome (runStationarity step [[]] init) == (1,4)
#guard outcome (runStationarity step [[0]] init) == (1,4)
#guard outcome (runStationarity step [[0,16]] init) == (2,2)
#guard outcome (runStationarity step [[0,16],[0]] init) == (1,2)
#guard outcome (runStationarity step (List.replicate 11 [0,16]) init) == (0,1/128)
#guard outcome (runStationarity step [[16]] {init with position := fun _ => 1/100}) == (0,1/100)
#guard outcome (runStationarity step [[16]] {init with position := fun _ => -1/100}) == (0,-1/100)
end Round36StationaritySmoke

namespace Round37VISmoke
open AxiomInfer.Variational AxiomInfer.Numerics AxiomInfer.Probability

def p0 : ADVIPrecision := ⟨0,0,1,0⟩
def p1 : ADVIPrecision := ⟨16,8,2,8⟩
def pt (x : ℚ) : RatInterval := RatInterval.point x
def good : GaussianDraw RatInterval := ⟨false,pt (1/2),pt (1/2)⟩
def bad : GaussianDraw RatInterval := ⟨false,pt 1,pt 1⟩
def unclear : GaussianDraw RatInterval := ⟨false,⟨0,1,by norm_num⟩,pt (1/2)⟩
def source (p : ADVIPrecision) : RawBatchBoxes 1 1 1 :=
  fun _ _ _ => if p.bits = 0 then unclear else good
def mf : MeanFieldState 1 := ⟨fun _ => 3,fun _ => 0⟩
def fr : FullRankState 2 := ⟨fun _ => 3,fun _ => 0,fun _ _ => 2⟩
def grad {d : Nat} (_ : ADVIPrecision) (_ : Box d) : Box d := fun _ => pt 0
def readMF (o : Option (ADVIPrecision × Option (MeanFieldState 1))) :=
  o.map (fun v => (v.1.bits,v.2.map (fun s => (s.location 0,s.logScale 0))))
def readFR (o : Option (ADVIPrecision × Option (FullRankState 2))) :=
  o.map (fun v => (v.1.bits,v.2.map (fun s => (s.location 0,s.logDiagonal 1,s.strictLower 1 0))))
#guard (searchADVIPrecision (S := Nat) (fun _ => some (some 1)) []).isNone
#guard (searchADVIPrecision (S := Nat) (fun _ => none) [p0,p1]).isNone
#guard (searchADVIPrecision (S := Nat) (fun p => if p.bits = 0 then none else some (some 7)) [p0,p1]).map (fun a => (a.1.bits,a.2)) == some (16,some 7)
#guard (searchADVIPrecision (S := Nat) (fun p => if p.bits = 0 then some none else some (some 7)) [p0,p1]).map (fun a => (a.1.bits,a.2)) == some (0,none)
#guard (boxBatchDraws (fun _ _ _ => good : RawBatchBoxes 2 3 4) 0 0).length == 4
#guard (rawMeanFieldSearch (1/2) (1/16) mf grad source [p0]).isNone
#guard readMF (rawMeanFieldSearch (1/2) (1/16) mf grad source [p0,p1]) == some (16,some (3,1/2))
#guard readMF (rawMeanFieldSearch (1/2) (1/16) mf grad (fun _ _ _ _ => bad : ADVIPrecision → RawBatchBoxes 1 1 1) [p0,p1]) == some (0,none)
#guard readMF (rawMeanFieldSearch (1/2) (1/16) mf grad (fun _ _ _ i => Fin.elim0 i : ADVIPrecision → RawBatchBoxes 1 1 0) [p1]) == some (16,none)
#guard (rawMeanFieldSearch (1/2) (1/16) mf grad (fun _ j _ _ => Fin.elim0 j : ADVIPrecision → RawBatchBoxes 0 1 1) [p1]).isNone
#guard readMF (rawMeanFieldSearch (1/2) (1/16) mf grad (fun _ j _ _ => if j.val = 0 then good else bad : ADVIPrecision → RawBatchBoxes 2 1 1) [p1]) == some (16,none)
#guard readFR (rawFullRankSearch (1/2) (1/16) fr grad (fun p _ _ _ => if p.bits = 0 then unclear else good : ADVIPrecision → RawBatchBoxes 2 2 1) [p0,p1]) == some (16,some (3,1/2,2))
#guard readFR (rawFullRankSearch (1/2) (1/16) fr grad (fun _ _ i _ => if i.val = 0 then good else bad : ADVIPrecision → RawBatchBoxes 2 2 1) [p1]) == some (16,none)
end Round37VISmoke

namespace Round40AdaptiveSmoke
open AxiomInfer.SMC AxiomInfer.Numerics

def pt (x : ℚ) : RatInterval := RatInterval.point x
def input : ContinuousBoxState Nat 2 := (fun i => 10+i.val,pt 5)
def stage (w : ℚ) (inc : Nat) : ContinuousBoxInput Nat 2 :=
  ⟨fun _ _ => pt w,fun j => pt (if j.val = 0 then 1/4 else 3/4),fun a _ i => some (a i+inc)⟩
def ref : AdaptiveBoxStage Nat 2 := ⟨fun _ => some false,stage 2 1,some (stage 3 4)⟩
def alt : AdaptiveBoxStage Nat 2 := {ref with choose := fun _ => some true}
def skip : AdaptiveBoxStage Nat 2 := ⟨fun _ => some true,{stage 0 0 with mutate := fun _ _ _ => none},none⟩
def extinct : AdaptiveBoxStage Nat 2 := {ref with reference := stage 0 0}
def unclear : AdaptiveBoxStage Nat 2 := {ref with choose := fun _ => none}
def mutateFail : AdaptiveBoxStage Nat 2 := {ref with reference := {stage 1 0 with mutate := fun _ _ _ => none}}
def dependent : AdaptiveBoxStage Nat 2 := {ref with choose := fun a => some (decide (11 ≤ a.1 0))}
def unpack (o : Option (Option (ContinuousBoxState Nat 2))) :=
  o.map (Option.map (fun a => (a.1 0,a.1 1,a.2.lo,a.2.hi)))
def unpackSearch (o : Option (Nat × Option (ContinuousBoxState Nat 2))) :=
  o.map (fun a => (a.1,a.2.map (fun b => (b.1 0,b.1 1,b.2.lo,b.2.hi))))
#guard strictBoxChoice (pt 1) (pt 2) == some true
#guard strictBoxChoice (pt 2) (pt 2) == some false
#guard strictBoxChoice ⟨0,2,by norm_num⟩ (pt 1) == none
#guard essBoxChoice 16 2 (3/2) (fun _ => pt 1) == some false
#guard essBoxChoice 16 2 (3/2) (fun i => pt (if i.val = 0 then 3 else 0)) == some true
#guard essBoxChoice 16 2 2 (fun _ => pt 1) == some false
#guard essBoxChoice 16 2 2 (fun _ => ⟨0,2,by norm_num⟩) == none
#guard essBoxChoice 16 2 2 (fun _ => pt 0) == some false
#guard unpack (adaptiveBoxUpdate 16 ref input) == some (some (11,12,10,10))
#guard unpack (adaptiveBoxUpdate 16 alt input) == some (some (14,15,15,15))
#guard unpack (adaptiveBoxUpdate 16 skip input) == some (some (10,11,5,5))
#guard (adaptiveBoxUpdate 16 unclear input).isNone
#guard (adaptiveBoxUpdate 16 mutateFail input).isNone
#guard unpack (adaptiveBoxRun 16 [ref,dependent] input) == some (some (15,16,30,30))
#guard unpack (adaptiveBoxRun 16 [extinct,unclear] input) == some none
#guard unpack (adaptiveBoxRun 16 [skip,ref] input) == some (some (11,12,10,10))
#guard (adaptivePrecisionRun [fun _ => unclear] (fun _ => input) [0,8,16]).isNone
#guard unpackSearch (adaptivePrecisionRun [fun p => if p < 8 then unclear else skip,fun _ => ref] (fun _ => input) [0,4,8,16]) == some (8,some (11,12,10,10))
#guard unpackSearch (adaptivePrecisionRun [fun _ => extinct] (fun _ => input) [4,8]) == some (4,none)
#guard unpack (adaptiveBoxUpdate 16 (essNumericalStage 16 (stage 2 1) none (3/2) (fun _ i => pt (if i.val = 0 then 3 else 0))) input) == some (some (10,11,5,5))
end Round40AdaptiveSmoke

namespace Round41BootstrapSmoke
open AxiomInfer.SMC AxiomInfer.Numerics

def pt (x : ℚ) : RatInterval := RatInterval.point x
def input : ContinuousBoxState Nat 2 := (fun i => 10+i.val,pt 1)
def uniforms : Fin 2 → RatInterval := fun j => pt (if j.val = 0 then 1/4 else 3/4)
def constantWeights (w : ℚ) : (Fin 2 → Nat) → Fin 2 → RatInterval := fun _ _ => pt w
def link (w : ℚ) (inc : Nat) : ContinuousBoxInput Nat 2 :=
  ⟨constantWeights w,uniforms,fun a _ i => some (a i+inc)⟩
def finalWeights : (Fin 2 → Nat) → Fin 2 → RatInterval := fun a i => pt (if a i % 2 = 0 then 0 else 2)
def unpack (o : Option (Option (ContinuousBoxState Nat 2))) :=
  o.map (Option.map (fun a => (a.1 0,a.1 1,a.2.lo,a.2.hi)))
def unpackSearch (o : Option (Nat × Option (ContinuousBoxState Nat 2))) :=
  o.map (fun a => (a.1,a.2.map (fun b => (b.1 0,b.1 1,b.2.lo,b.2.hi))))
#guard (terminalFilterBox finalWeights uniforms).mutate input.1 0 1 == some 11
#guard unpack (continuousBoxUpdate 16 (terminalFilterBox finalWeights uniforms) input) == some (some (11,11,1,1))
#guard unpack (continuousBoxUpdate 16 (terminalFilterBox (constantWeights 0) uniforms) input) == some none
#guard unpackSearch (bootstrapBoxPrecision [] (fun _ => finalWeights) (fun _ => uniforms) (fun _ => input) [16]) == some (16,some (11,11,1,1))
#guard unpackSearch (bootstrapBoxPrecision [fun _ => link 2 1] (fun _ => finalWeights) (fun _ => uniforms) (fun _ => input) [16]) == some (16,some (11,11,2,2))
#guard unpackSearch (bootstrapBoxPrecision [fun _ => link 2 1,fun _ => link 3 2] (fun _ => finalWeights) (fun _ => uniforms) (fun _ => input) [16]) == some (16,some (13,13,6,6))
#guard unpackSearch (bootstrapBoxPrecision [fun _ => link 0 1] (fun _ => finalWeights) (fun _ => uniforms) (fun _ => input) [16]) == some (16,none)
#guard unpackSearch (bootstrapBoxPrecision [fun _ => link 2 1] (fun _ => constantWeights 0) (fun _ => uniforms) (fun _ => input) [16]) == some (16,none)
#guard (bootstrapBoxPrecision [fun _ => {link 1 1 with mutate := fun _ _ _ => none}] (fun _ => finalWeights) (fun _ => uniforms) (fun _ => input) [16]).isNone
#guard (bootstrapBoxPrecision [] (fun _ => fun _ _ => ⟨0,2,by norm_num⟩) (fun _ => uniforms) (fun _ => input) [4,8]).isNone
#guard unpackSearch (bootstrapBoxPrecision [] (fun p => if p < 8 then fun _ _ => ⟨0,2,by norm_num⟩ else finalWeights) (fun _ => uniforms) (fun _ => input) [4,8,16]) == some (8,some (11,11,1,1))
#guard (bootstrapBoxPrecision [] (fun _ => finalWeights) (fun _ => uniforms) (fun _ => input) []).isNone
end Round41BootstrapSmoke

namespace Round42AnnealingSmoke
open AxiomInfer.SMC AxiomInfer.Numerics

def pt (x : ℚ) : RatInterval := RatInterval.point x
def pilot : Fin 2 → RatInterval := fun i => pt (if i.val = 0 then 1 else 2)
def ambiguous : Fin 2 → RatInterval := fun i => if i.val = 0 then pt 1 else ⟨1,2,by norm_num⟩
def input : ContinuousBoxState Nat 2 := (fun i => 10+i.val,pt 1)
def stage (w : ℚ) (k d : Nat) : ContinuousBoxInput Nat 2 :=
  ⟨fun _ _ => pt w,fun j => pt (if j.val = 0 then 1/4 else 3/4),fun a _ i => some (a i+k+d)⟩
def readRun (o : Option (Nat × Option (ContinuousBoxState Nat 2))) :=
  o.map (fun v => (v.1,v.2.map (fun b => (b.1 0,b.1 1,b.2.lo,b.2.hi))))
#guard (annealPowerBox ⟨1,2,by norm_num⟩ 3).hi == 8
#guard (annealPowerBox ⟨1,2,by norm_num⟩ 3).lo == 1
#guard annealCandidates 4 == [4,3,2,1]
#guard annealPartition 5 2 == [2,2,1]
#guard annealPartition 6 3 == [3,3]
#guard guardedAnnealPlan 16 2 3 (7/5) pilot == some (some [2,1])
#guard guardedAnnealPlan 16 2 3 (9/5) pilot == some (some [1,1,1])
#guard guardedAnnealPlan 16 2 3 1 pilot == some (some [3])
#guard guardedAnnealPlan 16 2 3 2 pilot == some none
#guard guardedAnnealPlan 16 2 3 1 (fun _ => pt 0) == some none
#guard guardedAnnealPlan 16 0 3 1 Fin.elim0 == some none
#guard guardedAnnealPlan 16 2 0 1 pilot == some none
#guard guardedAnnealPlan 16 2 3 (7/5) ambiguous == none
#guard annealPilotPrecision 2 3 (7/5) (fun p => if p < 8 then ambiguous else pilot) [4,8,16] == some (8,some [2,1])
#guard annealPilotPrecision 2 3 (7/5) (fun _ => ambiguous) [4,8,16] == none
#guard annealPilotPrecision 2 3 2 (fun p => if p < 8 then pilot else fun _ => pt 1) [4,8] == some (4,none)
#guard readRun (annealProductionPrecision (fun _ => stage 2) [2,1] (fun _ => input) [16]) == some (16,some (15,16,8,8))
#guard readRun (annealProductionPrecision (fun _ => stage 2) [3] (fun _ => input) [16]) == some (16,some (13,14,8,8))
#guard readRun (annealProductionPrecision (fun _ => stage 2) [1,1,1] (fun _ => input) [16]) == some (16,some (16,17,8,8))
#guard readRun (annealProductionPrecision (fun _ => stage 0) [2,1] (fun _ => input) [16]) == some (16,none)
#guard (annealProductionPrecision (fun _ k d => {stage 2 k d with mutate := fun _ _ _ => none}) [2,1] (fun _ => input) [4,8]).isNone
#guard readRun (annealProductionPrecision (fun p k d => if p < 8 then {stage 2 k d with mutate := fun _ _ _ => none} else stage 2 k d) [2,1] (fun _ => input) [4,8,16]) == some (8,some (15,16,8,8))
end Round42AnnealingSmoke


section Round43PolynomialMetric
open AxiomInfer.RMHMC AxiomInfer.HMC AxiomInfer.Numerics

private def r43x : PolyExpr := .var
private def r43q : PolyExpr := .mul (.constant (1/2)) (.mul r43x r43x)
private def r43quartic : PolyExpr := .add r43q (.mul (.constant (1/4)) (.mul (.mul r43x r43x) (.mul r43x r43x)))
private def r43negative : PolyExpr := .mul (.constant (-1)) r43q
private def r43within (a : RatInterval) (x : ℚ) : Bool := decide (a.lo ≤ x ∧ x ≤ a.hi)
private def r43inside (a : RatInterval) (lo hi : ℚ) : Bool := decide (lo ≤ a.lo ∧ a.hi ≤ hi)
private def r43signed (x : ℚ) := scalarMetricBox 1 10 4 (RatInterval.point x)

-- Exact polynomial derivatives are evaluated from the same tree.
#guard r43within (r43quartic.box (RatInterval.point 2)) 6
#guard r43within (r43quartic.diff.box (RatInterval.point 2)) 10
#guard r43within (r43quartic.diff.diff.box (RatInterval.point 2)) 13
#guard r43within (r43quartic.diff.diff.diff.box (RatInterval.point 2)) 12
#guard r43inside (r43quartic.diff.diff.box (RatInterval.point 2)) 13 13
#guard (r43signed 1).isSome
#guard (r43signed (-1)).isSome
#guard ((r43signed 1).map (fun b => (b.mass.lo,b.mass.hi))) == ((r43signed (-1)).map (fun b => (b.mass.lo,b.mass.hi)))
#guard ((r43signed 1).map (fun b => (b.slope.lo,b.slope.hi))) == ((r43signed (-1)).map (fun b => (-b.slope.hi,-b.slope.lo)))
#guard ((r43signed 1).map (fun b => r43inside b.mass 1 2 && r43inside b.slope 0 1)) == some true
#guard ((r43signed 0).map (fun b => r43inside b.mass 1 1 && r43inside b.slope 0 0)) == some true
#guard (scalarMetricBox 1 10 4 ⟨-1,1,by decide⟩).isNone
#guard (scalarMetricBox 0 10 4 (RatInterval.point 1)).isNone
#guard (scalarMetricBox 1 0 4 (RatInterval.point 1)).isNone
#guard (scalarMetricBox 1 10 0 (RatInterval.point 1)).isNone

#guard ((polynomialPhaseBox r43quartic 1 10 4 (RatInterval.point 0) (RatInterval.point 2)).map
  (fun b => r43inside b.force 0 0 && r43inside b.cross 0 0 && r43inside b.velocity 1 2)) == some true
#guard ((polynomialPhaseBox r43negative 1 10 4 (RatInterval.point 2) (RatInterval.point 0)).map
  (fun b => r43inside b.force (-2) (-2) && r43inside b.velocity 0 0 && r43inside b.cross 0 0)) == some true
#guard ((polynomialScalarEnergyBox r43x 1 10 4 2 (RatInterval.point 2) (RatInterval.point 3)).map
  (fun b => r43inside b (13/2) (13/2))) == some true

private def r43k : RootCandidate 1 := ⟨fun _ => ⟨0,2,by decide⟩,1/2,2⟩
private def r43d : RootCandidate 1 := ⟨fun _ => ⟨0,1,by decide⟩,1/2,2⟩
private def r43initial : Phase (BoxVec 1) := (boxPoint (fun _ => 0),boxPoint (fun _ => 1))
private def r43linearStep := polynomialLocalStep (fun _ : Fin 1 => r43x) 1 (1/2) 12 10 4 [r43k] [r43d] r43initial
#guard (r43linearStep.map (fun b => r43inside (b.1 0) (3/8) (3/8) && r43inside (b.2 0) (1/2) (1/2))) == some true
#guard (polynomialLocalStep (fun _ : Fin 1 => r43x) 1 (1/2) 12 10 4 [] [r43d] r43initial).isNone
private def r43dSmall : RootCandidate 1 := ⟨fun _ => ⟨0,1/4,by norm_num⟩,1/2,2⟩
#guard (polynomialLocalStep (fun _ : Fin 1 => r43quartic) 1 (1/8) 12 10 4 [r43k] [r43dSmall] r43initial).isSome

end Round43PolynomialMetric

section Round44CoupledAndZero
open AxiomInfer.RMHMC AxiomInfer.HMC AxiomInfer.Numerics

private def r44within (a : RatInterval) (x : ℚ) : Bool := decide (a.lo ≤ x ∧ x ≤ a.hi)
private def r44cross : RatInterval := ⟨-1/4,1/4,by norm_num⟩
private def r44narrow : RatInterval := ⟨-1/1024,1/1024,by norm_num⟩
private def r44metric := robustScalarMetricBox 1 10 4 r44cross
private def r44small := robustScalarMetricBox 1 10 4 r44narrow
#guard (scalarMetricBox 1 10 4 r44cross).isNone
#guard r44metric.isSome
#guard (r44metric.map (fun b => decide (0 < b.mass.lo) && r44within b.mass 1 && r44within b.slope 0)) == some true
#guard ((robustScalarMetricBox 1 10 4 ⟨0,1/4,by norm_num⟩).map (fun b => r44within b.mass 1 && r44within b.slope 0)) == some true
#guard ((robustScalarMetricBox 1 10 4 ⟨-1/4,0,by norm_num⟩).map (fun b => r44within b.mass 1 && r44within b.slope 0)) == some true
#guard ((zeroMetricBox 1 10 4 (RatInterval.point 0)).map (fun b => (b.mass.lo,b.mass.hi,b.slope.lo,b.slope.hi))) == some (1,1,0,0)
#guard ((robustScalarMetricBox 2 10 4 (RatInterval.point 0)).map (fun b => (b.mass.lo,b.mass.hi,b.slope.lo,b.slope.hi))) == some (1/2,1/2,0,0)
#guard (r44small.map (fun b => decide (b.mass.width < 1/10 ∧ b.slope.width < 1/10))) == some true
#guard (robustScalarMetricBox 0 10 4 r44cross).isNone
#guard (robustScalarMetricBox 1 0 4 r44cross).isNone
#guard (robustScalarMetricBox 1 10 0 r44cross).isNone

private def r44cubic : PolyExpr := .mul (.constant (1/6)) (.mul .var (.mul .var .var))
#guard ((polynomialPhaseBox r44cubic 1 10 4 r44cross (RatInterval.point 0)).map
  (fun b => r44within b.mass 1 && r44within b.force 0 && r44within b.velocity 0 && r44within b.cross 0)) == some true
#guard ((polynomialScalarEnergyBox r44cubic 1 10 4 12 r44narrow (RatInterval.point 0)).map (fun b => r44within b 0)) == some true
private def r44root : RootCandidate 1 := ⟨fun _ => ⟨-1/8,1/8,by norm_num⟩,1/2,2⟩
private def r44initial : Phase (BoxVec 1) := (boxPoint (fun _ => 0),boxPoint (fun _ => 0))
private def r44step := polynomialLocalStep (fun _ : Fin 1 => r44cubic) 1 (1/16) 12 10 4 [r44root] [r44root] r44initial
#guard (r44step.map (fun b => r44within (b.1 0) 0 && r44within (b.2 0) 0)) == some true

-- U(x,y) = x^2*y + 3*x*y^2 + 2. At (2,-1), U = 4.
-- The off-diagonal Hessian is 2*x + 6*y = -2; it is not diagonalized.
private def r44x : MultiPoly 2 := .var 0
private def r44y : MultiPoly 2 := .var 1
private def r44coupled : MultiPoly 2 := .add (.add (.mul (.mul r44x r44x) r44y)
  (.mul (.constant 3) (.mul r44x (.mul r44y r44y)))) (.constant 2)
private def r44q : Fin 2 → RatInterval := fun i => RatInterval.point (if i = 0 then 2 else -1)
private def r44v : Fin 2 → RatInterval := fun i => RatInterval.point (if i = 0 then 1 else 2)
private def r44D := coupledDerivativeBox r44coupled r44q
private def r44exact (a : RatInterval) (x : ℚ) : Bool := decide (a.lo = x ∧ a.hi = x)
#guard r44exact r44D.potential 4
#guard r44exact (r44D.gradient 0) 1
#guard r44exact (r44D.gradient 1) 8
#guard r44exact (r44D.hessian 0 0) (-2)
#guard r44exact (r44D.hessian 0 1) (-2)
#guard r44exact (r44D.hessian 1 0) (-2)
#guard r44exact (r44D.hessian 1 1) 12
#guard r44exact (r44D.third 0 0 1) 2
#guard r44exact (r44D.third 0 1 1) 6
#guard r44exact (r44D.third 1 1 1) 0
#guard r44exact (coupledHessianVectorBox 8 r44coupled r44q r44v 0) 6
#guard r44exact (coupledHessianVectorBox 8 r44coupled r44q r44v 1) (-22)
#guard r44exact (coupledHessianRateBox 8 r44coupled r44q r44v 0 0) 4
#guard r44exact (coupledHessianRateBox 8 r44coupled r44q r44v 0 1) 14
#guard r44exact (coupledHessianRateBox 8 r44coupled r44q r44v 1 1) 6
private def r44wide : Fin 2 → RatInterval := fun i => if i = 0 then ⟨1,3,by decide⟩ else ⟨-2,0,by decide⟩
#guard r44within ((coupledDerivativeBox r44coupled r44wide).hessian 0 1) (-2)
#guard r44within ((coupledDerivativeBox r44coupled r44wide).hessian 0 1) (-10)
#guard r44within ((coupledDerivativeBox r44coupled r44wide).hessian 0 1) 6
#guard r44exact ((coupledDerivativeBox (.constant 7 : MultiPoly 0) (fun i => Fin.elim0 i)).potential) 7
end Round44CoupledAndZero

-- Round 45 dense SoftAbs checks.

namespace Round45DD45Smoke
open AxiomInfer.RMHMC AxiomInfer.Numerics
private def pt := RatInterval.point
private def exactQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo = x ∧ b.hi = x)
private def inside (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
private def tight (b : RatInterval) (w : ℚ) : Bool := decide (b.width < w)
#guard exactQ (softAbsDDBox 1 10 4 (pt 0) (pt 0)) 0
#guard (softAbsOrderedQuotient 1 10 4 (pt 1) (pt 1)).isNone
#guard (softAbsOrderedQuotient 1 10 4 (pt 1) (pt 2)).isSome
#guard (softAbsOrderedQuotient 1 10 4 (pt 2) (pt 1)).isNone
#guard tight (softAbsDDBox 1 10 4 (pt 1) (pt 2)) (1/100)
#guard tight (softAbsDDBox 1 10 4 (pt 2) (pt 1)) (1/100)
#guard inside (softAbsDDBox 1 10 4 (pt (-1)) (pt 1)) 0
#guard tight (softAbsDDBox 1 10 4 (pt (-1)) (pt 1)) (1/100)
private def small : RatInterval := ⟨-1/1024,1/1024,by norm_num⟩
#guard inside (softAbsDDBox 1 10 4 small small) 0
#guard tight (softAbsDDBox 1 10 4 small small) (1/10)
#guard (let b := softAbsDDBox 1 0 0 (pt 1) (pt 2); decide (b.lo = -1 ∧ b.hi = 1))
end Round45DD45Smoke

namespace Round45Metric45Smoke
open AxiomInfer.RMHMC AxiomInfer.Numerics
private def pt := RatInterval.point
private def exactQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo = x ∧ b.hi = x)
private def inside (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
private def exactBasis : RatMat 2 := rationalRotation 0 1 (1/2)
private def exactSpectrum : Fin 2 → ℚ := fun i => if i = 0 then 1 else 2
private def exactHess := pointMatrix (rationalSpectralMatrix exactBasis exactSpectrum)
private def exactC := wholeBoxSpectralCandidate exactHess [{i := 0,j := 1,t := 1/2}]
#guard exactC.radius == 0
#guard spectralResidualCheck exactHess exactC.basis exactC.values exactC.radius
#guard (refinedDenseMetricBox 18 10 4 1 exactHess exactC).isSome
#guard (wholeBoxSpectralCandidate exactHess []).radius > 0
#guard (refinedDenseMetricBox 18 10 4 1 exactHess {exactC with basis := 0}).isNone
#guard (refinedDenseMetricBox 18 10 4 0 exactHess exactC).isNone
private def widened : BoxMat 2 := fun i j => inflate (exactHess i j) (1/1000)
private def wideC := wholeBoxSpectralCandidate widened [{i := 0,j := 1,t := 1/2}]
#guard wideC.radius > 0
#guard spectralResidualCheck widened wideC.basis wideC.values wideC.radius
#guard !(spectralResidualCheck widened wideC.basis wideC.values 0)
private def repeatedHess : BoxMat 2 := pointMatrix (0 : RatMat 2)
private def repeatedC := wholeBoxSpectralCandidate repeatedHess []
#guard repeatedC.radius == 0
#guard ((refinedDenseMetricBox 18 10 4 1 repeatedHess repeatedC).map
    (fun m => exactQ (m 0 0) 1 && exactQ (m 0 1) 0 && exactQ (m 1 1) 1)) == some true
private def emptyHess : BoxMat 0 := fun i => Fin.elim0 i
private def emptyC := wholeBoxSpectralCandidate emptyHess []
#guard emptyC.radius == 0
#guard spectralResidualCheck emptyHess emptyC.basis emptyC.values emptyC.radius
end Round45Metric45Smoke

namespace Round45Model45Smoke
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC
private def pt := RatInterval.point
private def exactQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo = x ∧ b.hi = x)
private def inside (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
private def x : MultiPoly 2 := .var 0
private def y : MultiPoly 2 := .var 1
private def cubic := MultiPoly.mul (MultiPoly.mul x x) y
private def qp : BoxVec 2 := fun _ => pt 0
private def rp : BoxVec 2 := fun i => pt (if i = 0 then 1 else 2)
private def cstep := coupledDensePhaseBox 18 10 4 4 1 cubic qp rp []
#guard (cstep.map (fun b => b.candidate.radius)) == some 0
#guard (cstep.map (fun b => exactQ (b.metric 0 0) 1 && exactQ (b.metric 0 1) 0 && exactQ (b.metric 1 1) 1)) == some true
#guard (cstep.map (fun b => exactQ (b.metricPartial 0 0 1) 0 && exactQ (b.metricPartial 1 0 0) 0)) == some true
#guard (cstep.map (fun b => exactQ (b.force 0) 0 && exactQ (b.force 1) 0)) == some true
#guard (cstep.map (fun b => exactQ (b.velocity 0) 1 && exactQ (b.velocity 1) 2)) == some true
#guard (cstep.map (fun b => exactQ b.energy (5/2))) == some true
-- U = x*y + x^2 + y^2, Hessian [[2,1],[1,2]], irrational basis.
private def cross := MultiPoly.add (.mul x y) (.add (.mul x x) (.mul y y))
private def q1 : BoxVec 2 := fun i => pt (if i = 0 then 1 else 2)
private def r0 : BoxVec 2 := fun _ => pt 0
private def rotations : List (Rotation 2) := [{i := 0,j := 1,t := 414214/1000000}]
private def coupled := coupledDensePhaseBox 20 10 16 4 1 cross q1 r0 rotations
#guard (coupled.map (fun b => decide (0 < b.candidate.radius ∧ b.candidate.radius < 1/1000))) == some true
#guard (coupled.map (fun b => inside (b.force 0) 4 && inside (b.force 1) 5 && exactQ (b.velocity 0) 0 && exactQ (b.velocity 1) 0)) == some true
#guard (coupledDensePhaseBox 18 10 4 4 0 cross q1 r0 rotations).isNone
end Round45Model45Smoke

-- Round 46 focused regression checks.

open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC
namespace Round46Smoke
private def pt := RatInterval.point
private def exactQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo = x ∧ b.hi = x)
private def inside (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
private def tiny : RatInterval := inflate (pt 0) (1/1048576)
private def smallH : BoxMat 2 := fun _ _ => tiny
private def smallC := wholeBoxSpectralCandidate smallH []
private def direction : BoxMat 2 := pointMatrix 1
private def coarse := coarseMetricDerivativeBox direction
private def refined := residualAwareMetricDerivativeBox 10 4 1 smallH direction smallC
#guard smallC.radius > 0
#guard spectralResidualCheck smallH smallC.basis smallC.values smallC.radius
#guard inside (candidateSpectrumHull smallC) 0
#guard inside (candidateSpectrumHull smallC) (1/1048576)
#guard inside (candidateSpectrumHull smallC) (-1/1048576)
#guard inside (refined 0 0) 0
#guard (refined 0 0).width < (coarse 0 0).width
#guard (refined 0 1).width < (coarse 0 1).width
#guard (let b := residualAwareMetricDerivativeBox 10 4 1 smallH direction {smallC with basis := 0} 0 0;
  decide (b.lo = (coarse 0 0).lo ∧ b.hi = (coarse 0 0).hi))
#guard exactQ (candidateSpectrumHull (wholeBoxSpectralCandidate (fun i : Fin 0 => Fin.elim0 i) [])) 0
#guard exactQ (intersectDerivativeBox (pt 1) (pt 2)) 1
#guard exactQ (intersectDerivativeBox tiny (pt 0)) 0

private def x : MultiPoly 2 := .var 0
private def y : MultiPoly 2 := .var 1
private def cubic := MultiPoly.mul (MultiPoly.mul x x) y
private def qp : BoxVec 2 := fun _ => pt 0
private def rp : BoxVec 2 := fun i => pt (if i = 0 then 1 else 2)
private def cfg : CoupledDenseConfig 2 := ⟨18,10,4,4,1,[]⟩
private def allZero (b : BoxMat 2) : Bool := decide (∀ i j, (b i j).lo = 0 ∧ (b i j).hi = 0)
#guard ((coupledKickJacobianBox cfg cubic (1/10) qp rp rp).map allZero) == some true
#guard ((coupledDriftJacobianBox cfg cubic (1/10) qp rp qp).map allZero) == some true
#guard (coupledKickJacobianBox {cfg with alpha := 0} cubic (1/10) qp rp rp).isNone
#guard (coupledDriftJacobianBox {cfg with alpha := 0} cubic (1/10) qp rp qp).isNone
#guard ((coupledConfigForce cfg cubic qp rp).map (fun b => exactQ (b 0) 0 && exactQ (b 1) 0)) == some true
#guard ((coupledConfigVelocity cfg cubic qp rp).map (fun b => exactQ (b 0) 1 && exactQ (b 1) 2)) == some true

-- A genuinely nonzero position derivative in the metric, with a
-- known positive kick and negative drift Jacobian at the point q=1,r=2.
private def v : MultiPoly 1 := .var 0
private def nonlinear : MultiPoly 1 := .mul (.constant (1/6)) (.mul (.mul v v) v)
private def p1 : BoxVec 1 := fun _ => pt 1
private def p2 : BoxVec 1 := fun _ => pt 2
private def c1 : CoupledDenseConfig 1 := ⟨20,12,16,8,1,[]⟩
#guard ((coupledKickJacobianBox c1 nonlinear (1/10) p1 p2 p2).map (fun b => decide (0 < (b 0 0).lo))) == some true
#guard ((coupledDriftJacobianBox c1 nonlinear (1/10) p1 p2 p1).map (fun b => decide ((b 0 0).hi < 0))) == some true
end Round46Smoke

-- Round 47 focused regression checks.

open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC
namespace Round47LocalSmoke
private def pt := RatInterval.point
private def inside (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
private def cfg : CoupledDenseConfig 1 := ⟨12,4,1,0,1,[]⟩
private def q : BoxVec 1 := fun _ => pt 0
private def p : BoxVec 1 := fun _ => pt 1
private def roots : RootCandidate 1 := ⟨fun _ => ⟨-2,2,by norm_num⟩,1/2,0⟩
private def flat : MultiPoly 1 := .constant 0
#guard (coupledLocalStep cfg flat (1/2) [] [roots] (q,p)).isNone
#guard (coupledKickRoot cfg flat (1/2) q p []).isNone
#guard (coupledDriftRoot cfg flat (1/2) q p []).isNone
#guard ((coupledConfigEnergy cfg flat (q,p)).map fun b => inside b (1/2)) == some true
#guard (coupledConfigEnergy {cfg with alpha := 0} flat (q,p)).isNone
private def flatStep := coupledLocalStep cfg flat (1/2) [roots] [roots] (q,p)
#guard (flatStep.map fun s => inside (s.output.1 0) (1/2) && inside (s.output.2 0) 1 && inside (s.half 0) 1) == some true
private def c0 : CoupledDenseConfig 0 := ⟨8,4,1,0,1,[]⟩
private def b0 : BoxVec 0 := fun i => Fin.elim0 i
private def r0 : RootCandidate 0 := ⟨b0,0,0⟩
#guard (coupledLocalStep c0 (.constant 0) (1/2) [r0] [r0] (b0,b0)).isSome
end Round47LocalSmoke


open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC AxiomInfer.Probability
namespace Round47MomentumSmoke
private def pt := RatInterval.point
private def inside (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
private def flat : MultiPoly 2 := .constant 0
private def q : BoxVec 2 := fun _ => pt 0
private def root := coupledMomentumFactorBox 20 10 16 12 1 flat q []
#guard (root.map fun b => inside (b 0 0) 1 && inside (b 1 1) 1 && inside (b 0 1) 0 && inside (b 1 0) 0) == some true
#guard (coupledMomentumFactorBox 20 10 16 12 0 flat q []).isNone
private def good (neg : Bool) : List (GaussianDraw RatInterval) := [⟨neg,pt (1/2),pt (1/2)⟩]
private def bad : List (GaussianDraw RatInterval) := [⟨false,pt 1,pt 1⟩]
private def unclear : List (GaussianDraw RatInterval) := [⟨false,pt 1,⟨1/2,1,by norm_num⟩⟩]
private def r := coupledMomentumRefreshBox 20 12 16 12 1 flat q [] (fun i => good (i=1))
#guard r.map Option.isSome == some true
#guard (r.map (Option.map fun b => decide (0 < (b 0).lo ∧ (b 1).hi < 0))) == some (some true)
#guard (coupledMomentumRefreshBox 20 12 16 12 1 flat q [] (fun _ => [])).map Option.isNone == some true
#guard (coupledMomentumRefreshBox 20 12 16 12 1 flat q [] (fun i => if i=0 then bad else good true)).map Option.isNone == some true
#guard (coupledMomentumRefreshBox 20 12 16 12 1 flat q [] (fun i => if i=0 then bad else unclear)).isNone
#guard (coupledMomentumRefreshBox 20 12 16 12 0 flat q [] (fun i => good (i=1))).isNone
-- A genuinely coupled Hessian and nonzero backward residual.
private def x : MultiPoly 2 := .var 0
private def y : MultiPoly 2 := .var 1
private def cross : MultiPoly 2 := .add (.mul x y) (.add (.mul x x) (.mul y y))
private def rs : List (Rotation 2) := [{i := 0,j := 1,t := 414214/1000000}]
private def hess := (coupledDerivativeBox cross q).hessian
private def c := wholeBoxSpectralCandidate hess rs
#guard c.radius > 0
#guard (coupledMomentumFactorBox 20 12 16 12 1 cross q rs).isSome
#guard (denseRootBox 20 12 16 12 1 hess {c with basis := 0}).isNone
#guard (coupledMomentumRefreshBox 20 12 16 12 1 cross q rs (fun i => good (i=1))).map Option.isSome == some true
#guard (coupledMomentumFactorBox (d := 0) 20 12 16 12 1 (.constant 0) (fun i => Fin.elim0 i) []).isSome
end Round47MomentumSmoke

-- Round 49: a failed energy oracle is not a rejection.
open AxiomInfer.RMHMC AxiomInfer.Numerics AxiomInfer.HMC
namespace Round49PartialSmoke
private def pt := RatInterval.point
private def a : Phase (BoxVec 1) := (fun _ => pt 0, fun _ => pt 0)
private def b : Phase (BoxVec 1) := (fun _ => pt 1, fun _ => pt 0)
private def E (z : Phase (BoxVec 1)) : Option RatInterval := some (z.1 0)
private def missInitial (z : Phase (BoxVec 1)) : Option RatInterval :=
  if (z.1 0).lo = 0 then none else E z
private def missCandidate (z : Phase (BoxVec 1)) : Option RatInterval :=
  if (z.1 0).lo = 1 then none else E z
private def which (v : Option (Phase (BoxVec 1))) : Option ℚ := v.map fun z => (z.1 0).lo
#guard (which (partialGuardedFinish E a (pt (-2)) (some (some b)))) == some 1
#guard (which (partialGuardedFinish E a (pt (-1)) (some (some b)))) == some 1
#guard (which (partialGuardedFinish E a (pt (-1/2)) (some (some b)))) == some 0
#guard (partialGuardedFinish E a ⟨-2,0,by norm_num⟩ (some (some b))).isNone
#guard (partialGuardedFinish missInitial a (pt (-2)) (some (some b))).isNone
#guard (partialGuardedFinish missCandidate a (pt (-1/2)) (some (some b))).isNone
#guard (which (partialGuardedFinish (fun _ => none) a (pt (-2)) (some none))) == some 0
#guard (partialGuardedFinish E a (pt (-2)) none).isNone
#guard (partialGuardedFinish (fun _ => none) a (pt (-2)) (some (some b))).isNone
#guard (which (partialGuardedFinish E b (pt 0) (some (some a)))) == some 0
end Round49PartialSmoke

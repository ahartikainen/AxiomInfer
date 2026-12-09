import AxiomInfer.Numerics.Escalation
import AxiomInfer.Probability.Categorical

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

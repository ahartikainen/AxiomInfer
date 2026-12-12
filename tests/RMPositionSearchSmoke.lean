import AxiomInferPositionProvider.Search

set_option autoImplicit false
open AxiomInfer.Provider

private def attempt (p : Nat) : Option Nat := if p ≥ 4 then some (2*p) else none
#guard positionPrecisionSearch attempt [] == none
#guard positionPrecisionSearch attempt [0,1,2,3] == none
#guard positionPrecisionSearch attempt (List.range 5) == some (4,8)
#guard positionPrecisionSearch attempt [2,6,4] == some (6,12)
#guard positionPrecisionSearch attempt [4,4,5] == some (4,8)
#guard positionPrecisionSearch (fun _ => (none : Option Nat)) (List.range 20) == none
#guard positionPrecisionSearch (fun _ => some 0) [10,0] == some (10,0)

import AxiomInfer.Variational.SourcePrecision
import AxIProofs.AdviSearchAppend
set_option autoImplicit false
namespace AxiomInfer.Variational

theorem advi_search_prefix_exhaustion {S : Type*} (attempt : ADVIPrecision → Option (Option S)) (xs ys : List ADVIPrecision)
    (p : ADVIPrecision) (h : searchADVIPrecision attempt xs = some (p,none)) :
    searchADVIPrecision attempt (xs ++ ys) = some (p,none) := by
  rw [advi_search_append,h]
  rfl

end AxiomInfer.Variational

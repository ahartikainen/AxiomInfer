import AxiomInfer.Variational.SourcePrecision
set_option autoImplicit false
namespace AxiomInfer.Variational

theorem advi_search_append {S : Type*} (attempt : ADVIPrecision → Option (Option S)) (xs ys : List ADVIPrecision) :
    searchADVIPrecision attempt (xs ++ ys) = (searchADVIPrecision attempt xs).orElse (fun _ => searchADVIPrecision attempt ys) := by
  induction xs with
  | nil => rfl
  | cons q qs ih => cases h : attempt q <;> simp [searchADVIPrecision,h,ih]

end AxiomInfer.Variational

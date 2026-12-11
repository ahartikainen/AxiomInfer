import AxiomInfer.Variational.SourcePrecision
set_option autoImplicit false
namespace AxiomInfer.Variational

theorem advi_search_first_resolution {S : Type*} (attempt : ADVIPrecision → Option (Option S))
    (ps : List ADVIPrecision) (p : ADVIPrecision) (v : Option S)
    (h : searchADVIPrecision attempt ps = some (p,v)) :
    ∃ before after, ps = before ++ p :: after ∧ (∀ q ∈ before, attempt q = none) ∧ attempt p = some v := by
  induction ps with
  | nil => simp [searchADVIPrecision] at h
  | cons q qs ih =>
    cases he : attempt q with
    | none =>
      obtain ⟨before,after,hh,hb,hp⟩ := ih (by simpa [searchADVIPrecision,he] using h)
      refine ⟨q::before,after,by simp [hh],?_,hp⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact he
      · exact hb j hj
    | some w =>
      have heq : q = p ∧ w = v := by simpa [searchADVIPrecision,he] using h
      obtain ⟨rfl,rfl⟩ := heq
      exact ⟨[],qs,rfl,by simp,he⟩

end AxiomInfer.Variational

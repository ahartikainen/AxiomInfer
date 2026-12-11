import AxiomInfer.Execution.Tape
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace AxiomInfer.Execution

def bank2SelectBackend (admissible : Backend → Bool) : List Backend → Option Backend
  | [] => none
  | b::bs => if admissible b then some b else bank2SelectBackend admissible bs

theorem bank2_planner_only_admitted (admissible : Backend → Bool) (choices : List Backend) (out : Backend)
    (h : bank2SelectBackend admissible choices = some out) : out ∈ choices ∧ admissible out = true := by
  induction choices with
  | nil => simp [bank2SelectBackend] at h
  | cons b bs ih =>
    by_cases hb : admissible b = true
    · have he : b=out := Option.some.inj (by simpa [bank2SelectBackend,hb] using h)
      subst out
      exact ⟨by simp,hb⟩
    · have hs : bank2SelectBackend admissible bs = some out := by simpa [bank2SelectBackend,hb] using h
      obtain ⟨hm,ha⟩ := ih hs
      exact ⟨List.mem_cons_of_mem _ hm,ha⟩

end AxiomInfer.Execution

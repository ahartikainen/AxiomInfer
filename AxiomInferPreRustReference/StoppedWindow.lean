import AxiomInferPreRustReference.Execution
import AxiomInfer.Probability.Categorical
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false
namespace AxiomInfer.PreRustReference
open scoped BigOperators

/-- Canonically anchored exact trajectory, using the existing rational leapfrog. -/
def windowShift (h : ℚ) (s : Phase) : Nat → Phase
  | 0 => s
  | n+1 => leap h (windowShift h s n)

theorem window_shift_commute (h : ℚ) (s : Phase) (n : Nat) :
    windowShift h (leap h s) n = leap h (windowShift h s n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [windowShift,ih]

theorem window_shift_inverse (h : ℚ) (s : Phase) (n : Nat) :
    windowShift (-h) (windowShift h s n) n = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [windowShift]
    rw [← window_shift_commute,leap_inverse,ih]

def windowAnchor (h : ℚ) (root : Phase) (offset : Nat) : Phase := windowShift (-h) root offset

theorem window_anchor_recovers (h : ℚ) (root : Phase) (i : Nat) :
    windowShift h (windowAnchor h root i) i = root := by
  simpa only [windowAnchor,neg_neg] using window_shift_inverse (-h) root i

theorem window_anchor_reroot (h : ℚ) (a : Phase) (j : Nat) :
    windowAnchor h (windowShift h a j) j = a := window_shift_inverse h a j

/-- Absolute energy ceiling and generalized endpoint/momentum-sum U-turn
checks. The test depends on a common anchor and the canonical block, never
on the root. The energy ceiling must be held fixed under rerooting. -/
def windowNode (h ceiling : ℚ) (a : Phase) (d k : Nat) : Bool :=
  let first := k*2^d
  let states := (List.range (2^d)).map (fun i => windowShift h a (first+i))
  let momentum := (states.map Phase.p).sum
  decide (0 ≤ (windowShift h a first).p*momentum ∧
          0 ≤ (windowShift h a (first+2^d-1)).p*momentum) &&
    states.all (fun s => decide (energy s ≤ ceiling))

/-- Full subtree admission. Failed descendants cannot be revived by a
successful larger endpoint test. Leaves are always structurally admitted;
the separate weight mask excludes leaves outside the energy ceiling. -/
def windowAdmissible (test : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0,_ => true
  | d+1,k => test (d+1) k && windowAdmissible test d (2*k) && windowAdmissible test d (2*k+1)

/-- Partition the entire dyadic window into maximal admitted blocks.
A block is labeled by its leftmost offset. This top-down implementation
produces labels independently of a selected root. -/
def windowLabel (test : Nat → Nat → Bool) : Nat → Nat → Nat → Nat
  | 0,k,_ => k
  | d+1,k,i =>
    if windowAdmissible test (d+1) k then k*2^(d+1) else
    if i < (2*k+1)*2^d then windowLabel test d (2*k) i
    else windowLabel test d (2*k+1) i

theorem window_label_bounds (test : Nat → Nat → Bool) (d k i : Nat)
    (hi : k*2^d ≤ i ∧ i < (k+1)*2^d) :
    k*2^d ≤ windowLabel test d k i ∧ windowLabel test d k i ≤ i := by
  induction d generalizing k with
  | zero => simp [windowLabel] at *; omega
  | succ d ih =>
    simp only [windowLabel]
    split
    · exact ⟨le_rfl,hi.1⟩
    · have hleft : k*2^(d+1) = (2*k)*2^d := by rw [pow_succ]; ring
      have hright : (k+1)*2^(d+1) = (2*k+1+1)*2^d := by rw [pow_succ]; ring
      rw [hleft,hright] at hi
      rw [hleft]
      split
      · exact ih (2*k) ⟨hi.1,by assumption⟩
      · rename_i hmid
        have hr := ih (2*k+1) ⟨le_of_not_gt hmid,hi.2⟩
        exact ⟨le_trans (Nat.mul_le_mul_right _ (by omega)) hr.1,hr.2⟩

/-- Conditional finite selection law for *any* canonical partition and
nonnegative integer weights. Reuse the production-independent exact rank
selector and its preimage theorem, rather than inventing a second selector. -/
def windowWeights {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i : Fin n) : List Nat :=
  List.ofFn (fun j => if label j = label i then w j else 0)

def windowSelect {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i : Fin n) (r : Nat) : Option Nat :=
  Probability.selectRank (windowWeights label w i) r

def rankMass {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i j : Fin n) : ℚ :=
  (if label j = label i then (w j : ℚ) else 0) / ((windowWeights label w i).sum : ℚ)

theorem window_weights_reroot {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i j : Fin n)
    (h : label i = label j) : windowWeights label w i = windowWeights label w j := by simp [windowWeights,h]

theorem window_rank_count {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i j : Fin n) :
    ((Finset.range (windowWeights label w i).sum).filter (fun r => windowSelect label w i r = some j.val)).card =
      if label j = label i then w j else 0 := by
  unfold windowSelect
  rw [Probability.select_rank_count]
  · simp [Probability.weightAt,windowWeights,j.isLt]
  · simp [windowWeights]

theorem window_rank_total {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i : Fin n) (r : Nat)
    (hr : r < (windowWeights label w i).sum) : ∃ j : Fin n, windowSelect label w i r = some j.val ∧ label j = label i ∧ 0 < w j := by
  obtain ⟨k,hk,hkn,hpos⟩ := Probability.select_rank_total (windowWeights label w i) r hr
  have hlt : k < n := by simpa [windowWeights] using hkn
  let j : Fin n := ⟨k,hlt⟩
  refine ⟨j,hk,?_⟩
  change 0 < (Probability.weightAt (windowWeights label w i) j.val) at hpos
  simp only [Probability.weightAt,windowWeights,List.getElem?_ofFn, j.isLt, dite_true,Option.getD_some] at hpos
  split at hpos
  · exact ⟨by assumption,hpos⟩
  · omega

theorem window_rank_mass {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i j : Fin n) :
    rankMass label w i j =
      (((Finset.range (windowWeights label w i).sum).filter (fun r => windowSelect label w i r = some j.val)).card : ℚ) /
      ((windowWeights label w i).sum : ℚ) := by
  rw [window_rank_count]
  simp [rankMass,apply_ite]

/-- Exact pairwise detailed-balance identity for actual finite rank selection
on a common anchor. No assumption that the earlier diagnostic tree reroots.
This is the conditional weight law, not a continuous Gaussian source theorem. -/
theorem window_rank_flux {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i j : Fin n) :
    (w i : ℚ)*rankMass label w i j = (w j : ℚ)*rankMass label w j i := by
  by_cases h : label i = label j
  · have hs := window_weights_reroot label w i j h
    unfold rankMass
    rw [ite_eq_left h.symm,ite_eq_left h,hs]
    ring
  · simp [rankMass,h,Ne.symm h]

theorem window_positive_total {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i : Fin n)
    (hi : 0 < w i) : 0 < (windowWeights label w i).sum := by
  have hw : Probability.weightAt (windowWeights label w i) i.val = w i := by
    simp [Probability.weightAt,windowWeights,i.isLt]
  have hb := Probability.prefix_weight_bound (windowWeights label w i) i.val
  rw [hw] at hb
  omega

theorem window_rank_nonnegative {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i j : Fin n) :
    0 ≤ rankMass label w i j := by
  unfold rankMass
  split <;> positivity

theorem window_mass_total {n : Nat} (label : Fin n → Nat) (w : Fin n → Nat) (i : Fin n)
    (hi : 0 < w i) : (∑ j, rankMass label w i j) = 1 := by
  unfold rankMass
  rw [← Finset.sum_div]
  have he : (∑ j, if label j = label i then (w j : ℚ) else 0) = ((windowWeights label w i).sum : ℚ) := by
    simp only [windowWeights,List.sum_ofFn,Nat.cast_sum,apply_ite,Nat.cast_zero]
  rw [he]
  exact div_self (by exact_mod_cast (window_positive_total label w i hi).ne')

def canonicalLabels (h ceiling : ℚ) (a : Phase) (depth : Nat) : Fin (2^depth) → Nat :=
  fun j => windowLabel (windowNode h ceiling a) depth 0 j.val

def canonicalWeights (h ceiling : ℚ) (a : Phase) (depth : Nat) (weight : Phase → Nat) : Fin (2^depth) → Nat :=
  fun j => let x := windowShift h a j.val
    if energy x ≤ ceiling then weight x else 0

def rootPairMass (h c : ℚ) (D : Nat) (weight : Phase → Nat) (x : Phase) (i j : Fin (2^D)) : ℚ :=
  let a := windowAnchor h x i.val
  rankMass (canonicalLabels h c a D) (canonicalWeights h c a D weight) i j

def phaseWeight (c : ℚ) (weight : Phase → Nat) (x : Phase) : Nat := if energy x ≤ c then weight x else 0

/-- Reroot the *actual* anchor at the selected offset. Pairwise flux is
preserved including the reverse proposal, not just for a supplied table.
Uniform offset factors cancel. This is a finite exact-weight event law. -/
theorem root_pair_flux (h c : ℚ) (D : Nat) (w : Phase → Nat) (x : Phase) (i j : Fin (2^D)) :
    let y := windowShift h (windowAnchor h x i.val) j.val
    (phaseWeight c w x : ℚ) * rootPairMass h c D w x i j =
      (phaseWeight c w y : ℚ) * rootPairMass h c D w y j i := by
  dsimp only
  unfold rootPairMass
  rw [window_anchor_reroot]
  have hf := window_rank_flux (canonicalLabels h c (windowAnchor h x i.val) D)
    (canonicalWeights h c (windowAnchor h x i.val) D w) i j
  change (phaseWeight c w (windowShift h (windowAnchor h x i.val) i.val) : ℚ) * _ = _ at hf
  rw [window_anchor_recovers] at hf; exact hf

/-- Checked finite weighted window transition. The caller supplies the
integer weight function and a uniform integer offset/rank law separately.
This cannot silently certify approximate Boltzmann weights or IID draws. -/
structure WindowResult where
  anchor : Phase
  selected : Phase
  index : Nat
  labels : List Nat
  weights : List Nat
  deriving DecidableEq, Repr

def checkedWindow (h ceiling : ℚ) (depth : Nat) (root : Phase)
    (weight : Phase → Nat) (offset rank : Nat) : Option WindowResult := do
  if h ≤ 0 ∨ depth > 12 ∨ ceiling < energy root then none else
  if hi : offset < 2^depth then
    let a := windowAnchor h root offset
    let labels := canonicalLabels h ceiling a depth
    let weights := canonicalWeights h ceiling a depth weight
    let i : Fin (2^depth) := ⟨offset,hi⟩
    if weights i = 0 then none else
    let j ← windowSelect labels weights i rank
    if j < 2^depth then
      some ⟨a,windowShift h a j,j,List.ofFn labels,windowWeights labels weights i⟩
    else none
  else none

/-- The executable return is one of the positive-weight ranks in its actual
canonical block; it cannot select a divergent or masked-out leaf. -/
theorem checked_window_sound (h c : ℚ) (D : Nat) (root : Phase) (w : Phase → Nat) (i r : Nat)
    (out : WindowResult) (hr : checkedWindow h c D root w i r = some out) :
    ∃ (ii jj : Fin (2^D)), ii.val = i ∧ jj.val = out.index ∧
      out.anchor = windowAnchor h root i ∧ out.selected = windowShift h out.anchor jj.val ∧
      windowSelect (canonicalLabels h c out.anchor D) (canonicalWeights h c out.anchor D w) ii r = some jj.val ∧
      canonicalLabels h c out.anchor D jj = canonicalLabels h c out.anchor D ii ∧
      0 < canonicalWeights h c out.anchor D w jj ∧ energy out.selected ≤ c := by
  simp only [checkedWindow] at hr
  split at hr
  · contradiction
  · split at hr
    · rename_i hi
      let a := windowAnchor h root i
      let l := canonicalLabels h c a D
      let ws := canonicalWeights h c a D w
      let ii : Fin (2^D) := ⟨i,hi⟩
      change (if ws ii = 0 then none else do
        let j ← windowSelect l ws ii r
        if j < 2^D then some ⟨a,windowShift h a j,j,List.ofFn l,windowWeights l ws ii⟩ else none) = some out at hr
      split at hr
      · contradiction
      · cases hj : windowSelect l ws ii r with
        | none => simp [hj] at hr
        | some j =>
          rw [hj] at hr
          change (if j < 2^D then some ⟨a,windowShift h a j,j,List.ofFn l,windowWeights l ws ii⟩ else none) = some out at hr
          split at hr
          · rename_i hbound
            cases hr
            have interval := (Probability.select_rank_interval (windowWeights l ws ii) r j).mp hj
            have rlt := lt_of_lt_of_le interval.2.2 (Probability.prefix_weight_bound (windowWeights l ws ii) j)
            obtain ⟨jj,hj',hl,hw⟩ := window_rank_total l ws ii r rlt
            have heq : jj.val = j := Option.some.inj (hj'.symm.trans hj)
            refine ⟨ii,jj,rfl,heq,rfl,by rw [heq],hj',hl,hw,?_⟩
            change 0 < (if energy (windowShift h a jj.val) ≤ c then w (windowShift h a jj.val) else 0) at hw
            split at hw
            · rw [heq] at *; assumption
            · omega
          · contradiction
    · contradiction

end AxiomInfer.PreRustReference

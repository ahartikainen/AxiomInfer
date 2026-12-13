import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace AxiomInfer.FiniteReference

/-- Finite weighted law; exact rational probabilities, no finite-RNG claim. -/
abbrev Law (A : Type) := List (A × ℚ)

def expect {A : Type} (l : Law A) (f : A → ℚ) : ℚ :=
  (l.map (fun x => x.2 * f x.1)).sum

def mass {A : Type} (l : Law A) : ℚ := expect l (fun _ => 1)

def push {A B : Type} (l : Law A) (f : A → B) : Law B :=
  l.map (fun x => (f x.1,x.2))

def bind {A B : Type} (l : Law A) (f : A → Law B) : Law B :=
  l.flatMap (fun x => (f x.1).map (fun y => (y.1,x.2*y.2)))

def pureLaw {A : Type} (a : A) : Law A := [(a,1)]

theorem expect_append {A : Type} (l r : Law A) (f : A → ℚ) :
    expect (l ++ r) f = expect l f + expect r f := by
  simp [expect]

theorem expect_push {A B : Type} (l : Law A) (f : A → B) (g : B → ℚ) :
    expect (push l f) g = expect l (fun a => g (f a)) := by
  simp [expect,push,List.map_map,Function.comp_def]

theorem expect_scale {A : Type} (l : Law A) (p : ℚ) (f : A → ℚ) :
    expect (l.map (fun x => (x.1,p*x.2))) f = p * expect l f := by
  induction l with
  | nil => simp [expect]
  | cons a l ih => simp only [List.map_cons,expect,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem expect_bind {A B : Type} (l : Law A) (k : A → Law B) (f : B → ℚ) :
    expect (bind l k) f = expect l (fun a => expect (k a) f) := by
  induction l with
  | nil => simp [bind,expect]
  | cons a l ih =>
    change expect ((k a.1).map (fun y => (y.1,a.2*y.2)) ++ bind l k) f = _
    rw [expect_append,expect_scale,ih]
    rfl

theorem mass_bind {A B : Type} (l : Law A) (k : A → Law B)
    (h : ∀ a, mass (k a) = 1) : mass (bind l k) = mass l := by
  change expect (bind l k) (fun _ => 1) = mass l
  rw [expect_bind]
  change expect l (fun a => mass (k a)) = mass l
  have he : (fun a => mass (k a)) = (fun _ => (1 : ℚ)) := funext h
  rw [he]
  rfl

def bernoulli (p : ℚ) : Law Bool := [(false,1-p),(true,p)]

def indicator (b : Bool) : ℚ := if b then 1 else 0

theorem bernoulli_mass (p : ℚ) : mass (bernoulli p) = 1 := by
  simp [mass,expect,bernoulli]

theorem bernoulli_mean (p : ℚ) : expect (bernoulli p) indicator = p := by
  simp [expect,bernoulli,indicator]

def iid (p : ℚ) : Nat → Law (List Bool)
  | 0 => pureLaw []
  | n+1 => bind (bernoulli p) (fun b => push (iid p n) (List.cons b))

theorem iid_mass (p : ℚ) (n : Nat) : mass (iid p n) = 1 := by
  induction n with
  | zero => simp [iid,mass,expect,pureLaw]
  | succ n ih =>
    rw [iid,mass_bind _ _ (fun b => by simpa [mass,expect_push] using ih),bernoulli_mass]

def countTrue (xs : List Bool) : ℚ := (xs.map indicator).sum

theorem count_true_cons (b : Bool) (xs : List Bool) : countTrue (b::xs) = indicator b+countTrue xs := rfl

theorem expect_add {A : Type} (l : Law A) (f g : A → ℚ) :
    expect l (fun a => f a+g a) = expect l f+expect l g := by
  induction l with
  | nil => simp [expect]
  | cons a l ih => simp only [expect,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem expect_const {A : Type} (l : Law A) (c : ℚ) : expect l (fun _ => c) = c*mass l := by
  induction l with
  | nil => simp [expect,mass]
  | cons a l ih => simp only [expect,mass,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem iid_count_mean (p : ℚ) (n : Nat) : expect (iid p n) countTrue = (n : ℚ)*p := by
  induction n with
  | zero => simp [iid,expect,pureLaw,countTrue]
  | succ n ih =>
    rw [iid,expect_bind]
    have he (b : Bool) : expect (push (iid p n) (List.cons b)) countTrue = indicator b + (n : ℚ)*p := by
      rw [expect_push]
      simp only [count_true_cons,expect_add,expect_const,iid_mass,ih,mul_one]
    simp only [he,expect_add,bernoulli_mean,expect_const,bernoulli_mass,mul_one,Nat.cast_succ]
    ring

structure Pair where
  zero : ℚ
  one : ℚ
  deriving DecidableEq, Repr

def Pair.at (p : Pair) (b : Bool) : ℚ := if b then p.one else p.zero

def probability (p : ℚ) : Bool := decide (0 ≤ p ∧ p ≤ 1)

/-- A weighting stage, with optional propagation; none is terminal resampling. -/
structure Stage where
  likelihood : Pair
  mutation : Option Pair
  deriving DecidableEq, Repr

def Stage.valid (s : Stage) : Bool :=
  decide (0 ≤ s.likelihood.zero ∧ 0 ≤ s.likelihood.one) &&
  (s.mutation.all (fun m => probability m.zero && probability m.one))

def Stage.childTrue (s : Stage) (b : Bool) : ℚ :=
  match s.mutation with
  | none => indicator b
  | some m => m.at b

def totalWeight (s : Stage) (xs : List Bool) : ℚ := (xs.map s.likelihood.at).sum

def trueWeight (s : Stage) (xs : List Bool) : ℚ :=
  (xs.map (fun b => s.likelihood.at b * s.childTrue b)).sum

/-- Enumerate every ancestor and both possible mutation outcomes, including
zero-mass events. The ancestor index is retained in the event label. -/
structure Lane where
  ancestor : Nat
  child : Bool
  deriving DecidableEq, Repr

def laneEvents (s : Stage) (xs : List Bool) (i : Nat := 0) : Law Lane :=
  match xs with
  | [] => []
  | b::bs => [(⟨i,false⟩,s.likelihood.at b*(1-s.childTrue b)),
             (⟨i,true⟩,s.likelihood.at b*s.childTrue b)] ++ laneEvents s bs (i+1)

theorem lane_events_mass (s : Stage) (xs : List Bool) (i : Nat) :
    mass (laneEvents s xs i) = totalWeight s xs := by
  induction xs generalizing i with
  | nil => simp [laneEvents,mass,expect,totalWeight]
  | cons b bs ih =>
    simp only [laneEvents,mass,expect_append]
    change _ + mass (laneEvents s bs (i+1)) = _
    rw [ih]
    simp [expect,totalWeight]
    ring

theorem lane_events_true (s : Stage) (xs : List Bool) (i : Nat) :
    expect (laneEvents s xs i) (fun e => indicator e.child) = trueWeight s xs := by
  induction xs generalizing i with
  | nil => simp [laneEvents,expect,trueWeight]
  | cons b bs ih =>
    rw [laneEvents,expect_append,ih]
    simp [expect,trueWeight,indicator]

def laneProbability (s : Stage) (xs : List Bool) : ℚ := trueWeight s xs / totalWeight s xs

/-- The probability of a labelled ancestor/mutation event. Impossible and
out-of-range events have zero mass. -/
def eventWeight (s : Stage) (xs : List Bool) (e : Lane) : ℚ :=
  match xs[e.ancestor]? with
  | none => 0
  | some b => s.likelihood.at b * (if e.child then s.childTrue b else 1-s.childTrue b)

theorem event_weight_outside (s : Stage) (xs : List Bool) (e : Lane) (h : xs.length ≤ e.ancestor) :
    eventWeight s xs e = 0 := by
  simp [eventWeight,List.getElem?_eq_none_iff.mpr h]

theorem event_weight_zero (s : Stage) (xs : List Bool) (e : Lane) (b : Bool)
    (h : xs[e.ancestor]? = some b) (hw : s.likelihood.at b = 0) : eventWeight s xs e = 0 := by
  simp [eventWeight,h,hw]

structure State where
  population : List Bool
  evidence : ℚ
  cursor : Nat
  deriving DecidableEq, Repr

structure Tape where
  cursor : Nat
  lanes : List Lane
  deriving DecidableEq, Repr

inductive Result where
  | live : State → Result
  | extinct : Nat → Result
  deriving DecidableEq, Repr

/-- No dropped lanes, invalid draws or silent redraws. Extinction is explicit,
not an unresolved arithmetic result. An extinct stage consumes an empty tape. -/
def step (s : Stage) (x : State) (t : Tape) : Option Result :=
  if !s.valid || x.population.isEmpty || x.evidence ≤ 0 || t.cursor != x.cursor then none
  else if totalWeight s x.population = 0 then
    if t.lanes.isEmpty then some (.extinct (x.cursor+1)) else none
  else if t.lanes.length != x.population.length ||
      !(t.lanes.all (fun e => decide (0 < eventWeight s x.population e))) then none
  else some (.live ⟨t.lanes.map Lane.child,x.evidence * totalWeight s x.population / x.population.length,x.cursor+1⟩)

def run : List (Stage × Tape) → Result → Option Result
  | [],r => some r
  | (s,t)::rest,.live x => (step s x t).bind (run rest)
  | _::_,.extinct k => some (.extinct k)

theorem step_wrong_cursor (s : Stage) (x : State) (t : Tape) (h : t.cursor ≠ x.cursor) :
    step s x t = none := by simp [step,h]

theorem step_live_cursor (s : Stage) (x : State) (t : Tape) (y : State) (h : step s x t = some (.live y)) :
    y.cursor = x.cursor+1 := by
  unfold step at h
  split at h
  · contradiction
  split at h
  · split at h <;> cases h
  split at h
  · contradiction
  · cases h; rfl

theorem step_live_length (s : Stage) (x : State) (t : Tape) (y : State) (h : step s x t = some (.live y)) :
    y.population.length = x.population.length := by
  unfold step at h
  split at h
  · contradiction
  split at h
  · split at h <;> cases h
  split at h
  · contradiction
  next hn =>
    cases h
    have hh : t.lanes.length = x.population.length := by
      by_contra he
      simp [he] at hn
    simpa using hh

theorem step_live_evidence (s : Stage) (x : State) (t : Tape) (y : State) (h : step s x t = some (.live y)) :
    y.evidence = x.evidence * totalWeight s x.population / x.population.length := by
  unfold step at h
  split at h
  · contradiction
  split at h
  · split at h <;> cases h
  split at h
  · contradiction
  · cases h; rfl

theorem run_extinct (ts : List (Stage × Tape)) (k : Nat) : run ts (.extinct k) = some (.extinct k) := by
  cases ts with
  | nil => rfl
  | cons a as => cases a; rfl

theorem run_append (a b : List (Stage × Tape)) (r : Result) :
    run (a++b) r = (run a r).bind (run b) := by
  induction a generalizing r with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨s,u⟩ := h
    cases r with
    | extinct k => simp [run,run_extinct]
    | live x =>
      simp only [List.cons_append,run]
      cases hs : step s x u with
      | none => rfl
      | some v => exact ih v

/-- Exact pushforward of independent labelled lanes after summing out the
ancestor labels. The terminal resampling stage has mutation = none. -/
def stageLaw (s : Stage) (r : Result) : Law Result :=
  match r with
  | .extinct k => pureLaw (.extinct k)
  | .live x =>
    if totalWeight s x.population = 0 then pureLaw (.extinct (x.cursor+1))
    else push (iid (laneProbability s x.population) x.population.length)
      (fun pop => .live ⟨pop,x.evidence * totalWeight s x.population / x.population.length,x.cursor+1⟩)

def filterLaw : List Stage → Result → Law Result
  | [],r => pureLaw r
  | s::ss,r => bind (stageLaw s r) (filterLaw ss)

def initialLaw (p : ℚ) (n : Nat) : Law Result := push (iid p n) (fun xs => .live ⟨xs,1,0⟩)

def hmmLaw (p : ℚ) (n : Nat) (ss : List Stage) : Option (Law Result) :=
  if n = 0 || !probability p || !(ss.all Stage.valid) then none
  else some (bind (initialLaw p n) (filterLaw ss))

theorem stage_mass (s : Stage) (r : Result) : mass (stageLaw s r) = 1 := by
  cases r with
  | extinct k => simp [stageLaw,pureLaw,mass,expect]
  | live x =>
    simp only [stageLaw]
    split
    · simp [pureLaw,mass,expect]
    · simpa [mass,expect_push] using iid_mass (laneProbability s x.population) x.population.length

theorem filter_mass (ss : List Stage) (r : Result) : mass (filterLaw ss r) = 1 := by
  induction ss generalizing r with
  | nil => simp [filterLaw,pureLaw,mass,expect]
  | cons s ss ih => rw [filterLaw,mass_bind _ _ ih,stage_mass]

theorem initial_mass (p : ℚ) (n : Nat) : mass (initialLaw p n) = 1 := by
  simpa [initialLaw,mass,expect_push] using iid_mass p n

theorem hmm_mass (p : ℚ) (n : Nat) (ss : List Stage) (l : Law Result) (h : hmmLaw p n ss = some l) :
    mass l = 1 := by
  unfold hmmLaw at h
  split at h
  · contradiction
  · cases h; rw [mass_bind _ _ (filter_mass ss),initial_mass]

def Result.evidence (r : Result) : ℚ := match r with
  | .extinct _ => 0
  | .live x => x.evidence

def Result.trueEstimate (r : Result) : ℚ := match r with
  | .extinct _ => 0
  | .live x => x.evidence * countTrue x.population / x.population.length

/-- Conditional expected evidence is the standard weight mean update. -/
theorem stage_evidence_mean (s : Stage) (x : State) :
    expect (stageLaw s (.live x)) Result.evidence = x.evidence * totalWeight s x.population / x.population.length := by
  simp only [stageLaw]
  split
  next h => simp [pureLaw,expect,Result.evidence,h]
  next _ =>
    rw [expect_push]
    simp [Result.evidence,expect_const,iid_mass]

/-- Nonnegative labelled event masses and their normalized probability. -/
theorem valid_likelihood (s : Stage) (h : s.valid = true) (b : Bool) : 0 ≤ s.likelihood.at b := by
  have hv : (0 ≤ s.likelihood.zero ∧ 0 ≤ s.likelihood.one) ∧
      s.mutation.all (fun m => probability m.zero && probability m.one) = true := by
    simpa [Stage.valid] using h
  have hw := hv.1
  cases b <;> simp [Pair.at,hw]

theorem valid_child (s : Stage) (h : s.valid = true) (b : Bool) :
    0 ≤ s.childTrue b ∧ s.childTrue b ≤ 1 := by
  have hv : (0 ≤ s.likelihood.zero ∧ 0 ≤ s.likelihood.one) ∧
      s.mutation.all (fun m => probability m.zero && probability m.one) = true := by
    simpa [Stage.valid] using h
  have hm := hv.2
  cases he : s.mutation with
  | none => cases b <;> simp [Stage.childTrue,he,indicator]
  | some m =>
    have hp : probability m.zero = true ∧ probability m.one = true := by
      simpa [he] using hm
    cases b
    · simpa [Stage.childTrue,he,Pair.at,probability] using hp.1
    · simpa [Stage.childTrue,he,Pair.at,probability] using hp.2

theorem weight_bounds (s : Stage) (hs : s.valid = true) (xs : List Bool) :
    0 ≤ trueWeight s xs ∧ trueWeight s xs ≤ totalWeight s xs := by
  induction xs with
  | nil => simp [trueWeight,totalWeight]
  | cons b bs ih =>
    have hw := valid_likelihood s hs b
    have hp := valid_child s hs b
    have h₀ := mul_nonneg hw hp.1
    have h₁ : s.likelihood.at b * s.childTrue b ≤ s.likelihood.at b := by
      simpa using mul_le_mul_of_nonneg_left hp.2 hw
    simp only [trueWeight,totalWeight,List.map_cons,List.sum_cons]
    exact ⟨add_nonneg h₀ ih.1,add_le_add h₁ ih.2⟩

theorem lane_probability_bounds (s : Stage) (hs : s.valid = true) (xs : List Bool)
    (ht : totalWeight s xs ≠ 0) : 0 ≤ laneProbability s xs ∧ laneProbability s xs ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := weight_bounds s hs xs
  have hp : 0 < totalWeight s xs := lt_of_le_of_ne (le_trans h₀ h₁) (Ne.symm ht)
  exact ⟨div_nonneg h₀ hp.le,(div_le_one hp).2 h₁⟩

theorem event_weight_nonneg (s : Stage) (hs : s.valid = true) (xs : List Bool) (e : Lane) :
    0 ≤ eventWeight s xs e := by
  unfold eventWeight
  cases h : xs[e.ancestor]? with
  | none => simp
  | some b =>
    have hp := valid_child s hs b
    apply mul_nonneg (valid_likelihood s hs b)
    cases e.child <;> simp_all

theorem iid_member_length (p : ℚ) (n : Nat) (a : List Bool × ℚ) (h : a ∈ iid p n) :
    a.1.length = n := by
  induction n generalizing a with
  | zero => simp [iid,pureLaw] at h; rw [h]; rfl
  | succ n ih =>
    simp only [iid,bind,List.mem_flatMap,List.mem_map,push] at h
    obtain ⟨b,_,y,⟨z,hz,hy⟩,ha⟩ := h
    subst y
    subst a
    simp [ih z hz]

theorem expect_congr {A : Type} (l : Law A) (f g : A → ℚ)
    (h : ∀ a ∈ l, f a.1 = g a.1) : expect l f = expect l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [expect,List.map_cons,List.sum_cons]
    rw [h a (by simp)]
    congr 1
    exact ih (fun a ha => h a (by simp [ha]))

theorem expect_factor {A : Type} (l : Law A) (f : A → ℚ) (c : ℚ) :
    expect l (fun a => c*f a) = c*expect l f := by
  induction l with
  | nil => simp [expect]
  | cons a l ih => simp only [expect,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

def sumTest (f : Bool → ℚ) (xs : List Bool) : ℚ := (xs.map f).sum

def bernoulliMean (p : ℚ) (f : Bool → ℚ) : ℚ := (1-p)*f false+p*f true

theorem bernoulli_test_mean (p : ℚ) (f : Bool → ℚ) :
    expect (bernoulli p) f = bernoulliMean p f := by simp [expect,bernoulli,bernoulliMean]

theorem iid_test_mean (p : ℚ) (n : Nat) (f : Bool → ℚ) :
    expect (iid p n) (sumTest f) = (n : ℚ)*bernoulliMean p f := by
  induction n with
  | zero => simp [iid,expect,pureLaw,sumTest]
  | succ n ih =>
    rw [iid,expect_bind]
    have he (b : Bool) : expect (push (iid p n) (List.cons b)) (sumTest f) = f b + (n : ℚ)*bernoulliMean p f := by
      rw [expect_push]
      change expect (iid p n) (fun xs => f b + sumTest f xs) = _
      rw [expect_add,expect_const,iid_mass,ih,mul_one]
    simp only [he,expect_add,bernoulli_test_mean,expect_const,bernoulli_mass,mul_one,Nat.cast_succ]
    ring

def Result.estimate (f : Bool → ℚ) (r : Result) : ℚ :=
  match r with
  | .extinct _ => 0
  | .live x => x.evidence * sumTest f x.population / x.population.length

def backward (s : Stage) (f : Bool → ℚ) (b : Bool) : ℚ :=
  s.likelihood.at b * bernoulliMean (s.childTrue b) f

theorem backward_sum (s : Stage) (f : Bool → ℚ) (xs : List Bool) :
    sumTest (backward s f) xs = totalWeight s xs*f false + trueWeight s xs*(f true-f false) := by
  induction xs with
  | nil => simp [sumTest,totalWeight,trueWeight]
  | cons b bs ih =>
    change backward s f b+sumTest (backward s f) bs = _
    rw [ih]
    simp only [backward,bernoulliMean,totalWeight,trueWeight,List.map_cons,List.sum_cons]
    ring

/-- The actual compressed finite stage law satisfies the unnormalized
Feynman–Kac test-function identity, for arbitrary rational test functions. -/
theorem stage_test_mean (s : Stage) (hs : s.valid = true) (r : Result) (f : Bool → ℚ) :
    expect (stageLaw s r) (Result.estimate f) = r.estimate (backward s f) := by
  cases r with
  | extinct k => simp [stageLaw,pureLaw,expect,Result.estimate]
  | live x =>
    simp only [stageLaw,Result.estimate]
    by_cases hz : totalWeight s x.population = 0
    · have hq : trueWeight s x.population = 0 := by
        obtain ⟨h₀,h₁⟩ := weight_bounds s hs x.population
        rw [hz] at h₁
        exact le_antisymm h₁ h₀
      simp [hz,hq,pureLaw,expect,Result.estimate,backward_sum]
    · rw [ite_eq_right hz,expect_push]
      have hn : (x.population.length : ℚ) ≠ 0 := by
        intro he
        have hl : x.population.length = 0 := by exact_mod_cast he
        have he' : x.population = [] := List.length_eq_zero_iff.mp hl
        simp [he',totalWeight] at hz
      let n : Nat := x.population.length
      let p := laneProbability s x.population
      let c := x.evidence * totalWeight s x.population / n / n
      have he : expect (iid p n) (fun pop => x.evidence * totalWeight s x.population / n * sumTest f pop / pop.length) =
          expect (iid p n) (fun pop => c*sumTest f pop) := by
        apply expect_congr
        intro a ha
        rw [iid_member_length p n a ha]
        dsimp [c]
        ring
      change expect (iid p n) (fun pop => x.evidence * totalWeight s x.population / n * sumTest f pop / pop.length) = _
      rw [he,expect_factor,iid_test_mean,backward_sum]
      dsimp [c,p,n,laneProbability,bernoulliMean]
      field_simp; ring

def backwardRun : List Stage → (Bool → ℚ) → Bool → ℚ
  | [],f => f
  | s::ss,f => backward s (backwardRun ss f)

theorem filter_test_mean (ss : List Stage) (hs : ss.all Stage.valid = true) (r : Result) (f : Bool → ℚ) :
    expect (filterLaw ss r) (Result.estimate f) = r.estimate (backwardRun ss f) := by
  induction ss generalizing r with
  | nil => simp [filterLaw,pureLaw,expect,backwardRun]
  | cons s ss ih =>
    have hv : s.valid = true ∧ ss.all Stage.valid = true := by simpa using hs
    rw [filterLaw,expect_bind]
    have he : (fun a => expect (filterLaw ss a) (Result.estimate f)) =
        (Result.estimate (backwardRun ss f)) := funext (fun a => ih hv.2 a)
    rw [he,stage_test_mean s hv.1]
    rfl

theorem initial_test_mean (p : ℚ) (n : Nat) (hn : 0 < n) (f : Bool → ℚ) :
    expect (initialLaw p n) (Result.estimate f) = bernoulliMean p f := by
  unfold initialLaw
  rw [expect_push]
  have he : expect (iid p n) (fun xs => Result.estimate f (.live ⟨xs,1,0⟩)) =
      expect (iid p n) (fun xs => (1/(n : ℚ))*sumTest f xs) := by
    apply expect_congr
    intro a ha
    simp only [Result.estimate,iid_member_length p n a ha]
    ring
  rw [he,expect_factor,iid_test_mean]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp

theorem hmm_test_unbiased (p : ℚ) (n : Nat) (ss : List Stage) (l : Law Result) (h : hmmLaw p n ss = some l)
    (f : Bool → ℚ) : expect l (Result.estimate f) = bernoulliMean p (backwardRun ss f) := by
  unfold hmmLaw at h
  split at h
  · contradiction
  next hv =>
    have hn : 0 < n := by
      by_contra hn
      have hzero : n = 0 := by omega
      simp [hzero] at hv
    have hs : ss.all Stage.valid = true := by
      cases he : ss.all Stage.valid <;> simp_all
    cases h
    rw [expect_bind]
    have he : (fun a => expect (filterLaw ss a) (Result.estimate f)) = Result.estimate (backwardRun ss f) :=
      funext (fun a => filter_test_mean ss hs a f)
    rw [he,initial_test_mean p n hn]

/-- All labelled events are tied to the deterministic tape reader, including
when an ancestor's weight is exactly zero. -/
theorem lane_events_label (s : Stage) (xs : List Bool) (i : Nat) (a : Lane × ℚ)
    (h : a ∈ laneEvents s xs i) : i ≤ a.1.ancestor ∧
      eventWeight s xs ⟨a.1.ancestor-i,a.1.child⟩ = a.2 := by
  induction xs generalizing i a with
  | nil => simp [laneEvents] at h
  | cons b bs ih =>
    simp only [laneEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h
    · rcases h with h | h
      · subst a; simp [eventWeight]
      · subst a; simp [eventWeight]
    · obtain ⟨ha,hb⟩ := ih (i+1) a h
      have he : a.1.ancestor-i = (a.1.ancestor-(i+1))+1 := by omega
      refine ⟨by omega,?_⟩
      simpa [eventWeight,he] using hb

theorem lane_events_actual (s : Stage) (xs : List Bool) (a : Lane × ℚ)
    (h : a ∈ laneEvents s xs 0) : eventWeight s xs a.1 = a.2 := by
  have he := (lane_events_label s xs 0 a h).2
  simpa using he

def normalizedEvents (s : Stage) (xs : List Bool) : Law Lane :=
  (laneEvents s xs 0).map (fun a => (a.1,a.2/totalWeight s xs))

theorem normalize_expect {A : Type} (l : Law A) (z : ℚ) (f : A → ℚ) :
    expect (l.map (fun a => (a.1,a.2/z))) f = expect l f/z := by
  have he : (fun a : A × ℚ => (a.1,a.2/z)) = (fun a => (a.1,z⁻¹*a.2)) := by
    funext a
    simp [div_eq_mul_inv,mul_comm]
  rw [he,expect_scale,div_eq_mul_inv,mul_comm]

theorem normalized_events_mass (s : Stage) (xs : List Bool) (h : totalWeight s xs ≠ 0) :
    mass (normalizedEvents s xs) = 1 := by
  unfold normalizedEvents mass
  rw [normalize_expect]
  change mass (laneEvents s xs 0)/totalWeight s xs = 1
  rw [lane_events_mass,div_self h]

theorem normalized_events_true (s : Stage) (xs : List Bool) :
    expect (normalizedEvents s xs) (fun a => indicator a.child) = laneProbability s xs := by
  rw [normalizedEvents,normalize_expect,lane_events_true,laneProbability]

theorem normalized_events_nonneg (s : Stage) (hs : s.valid = true) (xs : List Bool)
    (a : Lane × ℚ) (h : a ∈ normalizedEvents s xs) : 0 ≤ a.2 := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  rw [← lane_events_actual s xs b hb]
  have hw := weight_bounds s hs xs
  exact div_nonneg (event_weight_nonneg s hs xs b.1) (le_trans hw.1 hw.2)

/-- The probability of an arbitrary test of one child is exactly the
Bernoulli marginal obtained by summing the labelled resampling/mutation law. -/
theorem normalized_events_marginal (s : Stage) (xs : List Bool) (h : totalWeight s xs ≠ 0) (f : Bool → ℚ) :
    expect (normalizedEvents s xs) (fun a => f a.child) = expect (bernoulli (laneProbability s xs)) f := by
  have he : (fun a : Lane => f a.child) = (fun a => f false + (f true-f false)*indicator a.child) := by
    funext a
    cases a.child <;> simp [indicator]
  rw [he,expect_add,expect_const,expect_factor,normalized_events_mass s xs h,normalized_events_true,bernoulli_test_mean]
  unfold bernoulliMean
  ring

/-- Product of independent lanes; no identification of pseudorandom words
with independent draws is assumed. The law enumerates all labelled tapes. -/
def productLaw {A : Type} (l : Law A) : Nat → Law (List A)
  | 0 => pureLaw []
  | n+1 => bind l (fun a => push (productLaw l n) (List.cons a))

theorem iid_product (p : ℚ) (n : Nat) : iid p n = productLaw (bernoulli p) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iid,productLaw,ih]

/-- Compression of the full labelled independent tape enumeration is exact
for every test of the ordered child population (not just its count). -/
theorem labelled_product_marginal (s : Stage) (xs : List Bool) (h : totalWeight s xs ≠ 0) (n : Nat)
    (f : List Bool → ℚ) :
    expect (productLaw (normalizedEvents s xs) n) (fun es => f (es.map Lane.child)) =
      expect (iid (laneProbability s xs) n) f := by
  induction n generalizing f with
  | zero => simp [productLaw,iid,pureLaw,expect]
  | succ n ih =>
    rw [productLaw,iid,expect_bind,expect_bind]
    simp only [expect_push,List.map_cons]
    have he : (fun a : Lane => expect (productLaw (normalizedEvents s xs) n)
        (fun es => f (a.child::es.map Lane.child))) =
        (fun a => expect (iid (laneProbability s xs) n) (fun es => f (a.child::es))) := by
      funext a
      exact ih (fun es => f (a.child::es))
    rw [he]
    exact normalized_events_marginal s xs h (fun b => expect (iid (laneProbability s xs) n) (fun es => f (b::es)))


def Nonnegative {A : Type} (l : Law A) : Prop := ∀ a ∈ l, 0 ≤ a.2

theorem nonnegative_push {A B : Type} (l : Law A) (f : A → B) (h : Nonnegative l) : Nonnegative (push l f) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb

theorem nonnegative_bind {A B : Type} (l : Law A) (f : A → Law B) (h : Nonnegative l)
    (hf : ∀ a ∈ l, Nonnegative (f a.1)) : Nonnegative (bind l f) := by
  intro a ha
  obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg (h b hb) (hf b hb c hc)

theorem bernoulli_nonnegative (p : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) : Nonnegative (bernoulli p) := by
  intro a ha
  simp [bernoulli] at ha
  rcases ha with rfl | rfl <;> simp [hp]

theorem product_nonnegative {A : Type} (l : Law A) (h : Nonnegative l) (n : Nat) : Nonnegative (productLaw l n) := by
  induction n with
  | zero => intro a ha; simp [productLaw,pureLaw] at ha; subst a; simp
  | succ n ih => exact nonnegative_bind _ _ h (fun a _ => nonnegative_push _ _ ih)

theorem product_positive_support {A : Type} (l : Law A) (hl : Nonnegative l) (n : Nat)
    (a : List A × ℚ) (ha : a ∈ productLaw l n) (hp : 0 < a.2) :
    a.1.length = n ∧ ∀ x ∈ a.1, ∃ w : ℚ, 0 < w ∧ (x,w) ∈ l := by
  induction n generalizing a with
  | zero => simp [productLaw,pureLaw] at ha; subst a; simp
  | succ n ih =>
    simp only [productLaw,bind,List.mem_flatMap,List.mem_map,push] at ha
    obtain ⟨b,hb,y,⟨z,hz,rfl⟩,rfl⟩ := ha
    have hb' := hl b hb
    have hz' := product_nonnegative l hl n z hz
    have hp' : 0 < b.2 ∧ 0 < z.2 := by
      change 0 < b.2*z.2 at hp
      exact ⟨pos_of_mul_pos_left hp hz',pos_of_mul_pos_right hp hb'⟩
    obtain ⟨hlen,hs⟩ := ih z hz hp'.2
    refine ⟨by simp [hlen],?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨b.2,hp'.1,by simpa using hb⟩
    · exact hs x hx

theorem normalized_events_positive (s : Stage) (hs : s.valid = true) (xs : List Bool)
    (e : Lane) (w : ℚ) (h : (e,w) ∈ normalizedEvents s xs) (hp : 0 < w) : 0 < eventWeight s xs e := by
  obtain ⟨a,ha,he⟩ := List.mem_map.mp h
  have hw := weight_bounds s hs xs
  have ht := le_trans hw.1 hw.2
  have h₀ : a.2 = eventWeight s xs a.1 := (lane_events_actual s xs a ha).symm
  have hx : a.1 = e := congrArg Prod.fst he
  have hy : a.2/totalWeight s xs = w := congrArg Prod.snd he
  rw [← hx,← h₀]
  rw [← hy] at hp
  by_contra hn
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) ht)) hp

/-- Every positive-mass complete tape is admitted by the actual step and
has exactly the population and evidence used by the compressed law. -/
theorem labelled_step_refines (s : Stage) (hs : s.valid = true) (x : State)
    (he : 0 < x.evidence) (ht : totalWeight s x.population ≠ 0)
    (a : List Lane × ℚ) (ha : a ∈ productLaw (normalizedEvents s x.population) x.population.length)
    (hp : 0 < a.2) : step s x ⟨x.cursor,a.1⟩ = some (.live
      ⟨a.1.map Lane.child,x.evidence * totalWeight s x.population / x.population.length,x.cursor+1⟩) := by
  obtain ⟨hlen,hall⟩ := product_positive_support _ (normalized_events_nonneg s hs x.population) _ a ha hp
  have hn : x.population.isEmpty = false := by
    cases hx : x.population with
    | nil => simp [hx,totalWeight] at ht
    | cons b bs => simp
  have hl : a.1.all (fun e => decide (0 < eventWeight s x.population e)) = true := by
    rw [List.all_eq_true]
    intro e hem
    obtain ⟨w,hw,hm⟩ := hall e hem
    simpa using normalized_events_positive s hs x.population e w hm hw
  simp [step,hs,hn,not_le.mpr he,ht,hlen,hl]

theorem stage_nonnegative (s : Stage) (hs : s.valid = true) (r : Result) : Nonnegative (stageLaw s r) := by
  cases r with
  | extinct k => intro a ha; simp [stageLaw,pureLaw] at ha; subst a; simp
  | live x =>
    simp only [stageLaw]
    split
    · intro a ha; simp [pureLaw] at ha; subst a; simp
    next ht =>
      apply nonnegative_push
      rw [iid_product]
      exact product_nonnegative _ (bernoulli_nonnegative _ (lane_probability_bounds s hs x.population ht)) _

theorem filter_nonnegative (ss : List Stage) (hs : ss.all Stage.valid = true) (r : Result) : Nonnegative (filterLaw ss r) := by
  induction ss generalizing r with
  | nil => intro a ha; simp [filterLaw,pureLaw] at ha; subst a; simp
  | cons s ss ih =>
    have hv : s.valid = true ∧ ss.all Stage.valid = true := by simpa using hs
    exact nonnegative_bind _ _ (stage_nonnegative s hv.1 r) (fun a _ => ih hv.2 a.1)

theorem hmm_nonnegative (p : ℚ) (n : Nat) (ss : List Stage) (l : Law Result) (h : hmmLaw p n ss = some l) : Nonnegative l := by
  unfold hmmLaw at h
  split at h
  · contradiction
  next hv =>
    have hs : ss.all Stage.valid = true := by cases he : ss.all Stage.valid <;> simp_all
    have hp : probability p = true := by cases he : probability p <;> simp_all
    have hb : 0 ≤ p ∧ p ≤ 1 := by simpa [probability] using hp
    cases h
    apply nonnegative_bind _ _
    · unfold initialLaw
      apply nonnegative_push
      rw [iid_product]
      exact product_nonnegative _ (bernoulli_nonnegative p hb) _
    · exact fun a _ => filter_nonnegative ss hs a.1


def variance {A : Type} (l : Law A) (f : A → ℚ) : ℚ :=
  expect l (fun a => (f a)^2) - (expect l f)^2

theorem bernoulli_variance (p : ℚ) (f : Bool → ℚ) :
    variance (bernoulli p) f = p*(1-p)*(f true-f false)^2 := by
  simp only [variance,bernoulli_test_mean,bernoulliMean]
  ring

/-- Independent offspring sum: exact second moment, including an empty
product. This is a finite rational identity, not a CLT or an IEEE bound. -/
theorem iid_test_second (p : ℚ) (n : Nat) (f : Bool → ℚ) :
    expect (iid p n) (fun xs => (sumTest f xs)^2) =
      (n : ℚ)*bernoulliMean p (fun b => (f b)^2) +
      ((n : ℚ)^2-n)*(bernoulliMean p f)^2 := by
  induction n with
  | zero => simp [iid,expect,pureLaw,sumTest]
  | succ n ih =>
    rw [iid,expect_bind]
    have he (b : Bool) : expect (push (iid p n) (List.cons b)) (fun xs => (sumTest f xs)^2) =
        (f b)^2 + (2*f b)*((n : ℚ)*bernoulliMean p f) +
        ((n : ℚ)*bernoulliMean p (fun b => (f b)^2)+((n : ℚ)^2-n)*(bernoulliMean p f)^2) := by
      rw [expect_push]
      have hx : (fun xs => (sumTest f (b::xs))^2) =
          (fun xs => (f b)^2+(2*f b)*sumTest f xs+(sumTest f xs)^2) := by
        funext xs
        change (f b+sumTest f xs)^2 = _
        ring
      rw [hx,expect_add,expect_add,expect_const,iid_mass,expect_factor,iid_test_mean,ih,mul_one]
    simp only [he,expect_add,expect_const,bernoulli_mass,mul_one,bernoulli_test_mean,Nat.cast_succ]
    unfold bernoulliMean
    ring

theorem iid_test_variance (p : ℚ) (n : Nat) (f : Bool → ℚ) :
    variance (iid p n) (sumTest f) = (n : ℚ)*p*(1-p)*(f true-f false)^2 := by
  rw [variance,iid_test_second,iid_test_mean]
  unfold bernoulliMean
  ring

theorem iid_average_variance (p : ℚ) (n : Nat) (hn : 0 < n) (f : Bool → ℚ) :
    variance (iid p n) (fun xs => sumTest f xs / n) = p*(1-p)*(f true-f false)^2 / n := by
  have h₀ : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : (fun xs => sumTest f xs / (n : ℚ)) = fun xs => (1/(n : ℚ))*sumTest f xs := by
    funext xs
    ring
  have hs : (fun xs => (sumTest f xs/(n : ℚ))^2) = fun xs => (1/(n : ℚ))^2*(sumTest f xs)^2 := by
    funext xs
    ring
  rw [variance,he,hs,expect_factor,expect_factor,iid_test_second,iid_test_mean]
  unfold bernoulliMean
  field_simp; ring


def Result.hasSize (r : Result) (n : Nat) : Prop := match r with
  | .extinct _ => True
  | .live x => x.population.length = n

theorem initial_law_size (p : ℚ) (n : Nat) (a : Result × ℚ) (ha : a ∈ initialLaw p n) : a.1.hasSize n := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact iid_member_length p n b hb

theorem stage_law_size (s : Stage) (r : Result) (n : Nat) (h : r.hasSize n) (a : Result × ℚ)
    (ha : a ∈ stageLaw s r) : a.1.hasSize n := by
  cases r with
  | extinct k => simp [stageLaw,pureLaw] at ha; subst a; trivial
  | live x =>
    simp only [stageLaw] at ha
    split at ha
    · simp [pureLaw] at ha; subst a; trivial
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (iid_member_length _ _ b hb).trans h

theorem filter_law_size (ss : List Stage) (r : Result) (n : Nat) (h : r.hasSize n) (a : Result × ℚ)
    (ha : a ∈ filterLaw ss r) : a.1.hasSize n := by
  induction ss generalizing r a with
  | nil => simp [filterLaw,pureLaw] at ha; subst a; exact h
  | cons s ss ih =>
    simp only [filterLaw,bind,List.mem_flatMap,List.mem_map] at ha
    obtain ⟨b,hb,c,hc,rfl⟩ := ha
    exact ih b.1 (stage_law_size s r n h b hb) c hc

theorem hmm_law_size (p : ℚ) (n : Nat) (ss : List Stage) (l : Law Result) (h : hmmLaw p n ss = some l)
    (a : Result × ℚ) (ha : a ∈ l) : a.1.hasSize n := by
  unfold hmmLaw at h
  split at h
  · contradiction
  · cases h
    simp only [bind,List.mem_flatMap,List.mem_map] at ha
    obtain ⟨b,hb,c,hc,rfl⟩ := ha
    exact filter_law_size ss b.1 n (initial_law_size p n b hb) c hc

theorem sum_test_one (xs : List Bool) : sumTest (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => simp [sumTest]
  | cons b bs ih =>
    change 1 + sumTest (fun _ => 1) bs = ((bs.length+1 : Nat) : ℚ)
    rw [ih,Nat.cast_succ,add_comm]

theorem estimate_one (r : Result) (n : Nat) (hn : 0 < n) (h : r.hasSize n) :
    r.estimate (fun _ => 1) = r.evidence := by
  cases r with
  | extinct k => rfl
  | live x =>
    change x.population.length = n at h
    have hl : (x.population.length : ℚ) ≠ 0 := by
      rw [h]
      exact_mod_cast Nat.ne_of_gt hn
    simp only [Result.estimate,Result.evidence,sum_test_one]
    field_simp

/-- Actual evidence field of the admitted finite filter law is unbiased. -/
theorem hmm_evidence_unbiased (p : ℚ) (n : Nat) (hn : 0 < n) (ss : List Stage) (l : Law Result)
    (h : hmmLaw p n ss = some l) : expect l Result.evidence = bernoulliMean p (backwardRun ss (fun _ => 1)) := by
  rw [← hmm_test_unbiased p n ss l h (fun _ => 1)]
  apply expect_congr
  intro a ha
  exact (estimate_one a.1 n hn (hmm_law_size p n ss l h a ha)).symm

theorem hmm_true_unbiased (p : ℚ) (n : Nat) (ss : List Stage) (l : Law Result)
    (h : hmmLaw p n ss = some l) : expect l Result.trueEstimate = bernoulliMean p (backwardRun ss indicator) := by
  exact hmm_test_unbiased p n ss l h indicator

end AxiomInfer.FiniteReference

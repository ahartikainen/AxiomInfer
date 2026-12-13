import AxiomInferPreRustReference.Quadratic

set_option autoImplicit false
namespace AxiomInfer.PreRustReference

/-- A complete checked L-BFGS two-loop direction for finite history. Histories
are newest first. Curvature pairs with nonpositive s'y are rejected. -/
structure Curvature where
  s : V
  y : V
  deriving DecidableEq, Repr

def Curvature.valid (p : Curvature) : Bool := decide (0 < dot p.s p.y)
def firstLoop : List Curvature → V → V × List (Curvature × ℚ)
  | [], q => (q,[])
  | p::ps,q =>
    let a := dot p.s q/dot p.s p.y
    let (r,rest) := firstLoop ps (sub q (scale a p.y))
    (r,(p,a)::rest)

def secondLoop (ps : List (Curvature × ℚ)) (r : V) : V :=
  ps.foldl (fun x (p,a) => add x (scale (a-dot p.y x/dot p.s p.y) p.s)) r

def lbfgsRaw (g : V) (history : List Curvature) : V :=
  let (q,ps) := firstLoop history g
  let gamma := match history with
    | [] => 1
    | p::_ => dot p.s p.y/normSq p.y
  scale (-1) (secondLoop ps.reverse (scale gamma q))

def lbfgsDirection (g : V) (history : List Curvature) : Option V :=
  if !history.all Curvature.valid then none else
  if dot g (lbfgsRaw g history) < 0 then some (lbfgsRaw g history) else none

theorem lbfgs_direction_descent (g d : V) (hs : List Curvature)
    (h : lbfgsDirection g hs = some d) : dot g d < 0 := by
  simp only [lbfgsDirection] at h
  split at h
  · contradiction
  · split at h
    · cases h; assumption
    · contradiction

inductive Stop where
  | stationary | exhausted | nonPositiveCurvature | invalidHistory | unresolved
  deriving DecidableEq, Repr

structure OptState where
  x : V
  history : List Curvature
  steps : Nat
  deriving DecidableEq, Repr

/-- Atomic Armijo L-BFGS step; no mutation on an invalid direction or a failed search. -/
def optStep (m : Quad) (memory : Nat) (trials : List ℚ) (s : OptState) : Except Stop OptState :=
  if m.grad s.x = (0,0) then .error .stationary else
  match lbfgsDirection (m.grad s.x) s.history with
  | none => .error .invalidHistory
  | some d =>
    match armijo m s.x d (1/4) trials with
    | none => .error .unresolved
    | some x =>
      let p : Curvature := ⟨sub x s.x,sub (m.grad x) (m.grad s.x)⟩
      if p.valid then .ok ⟨x,(p::s.history).take memory,s.steps+1⟩ else .error .nonPositiveCurvature

theorem opt_step_descent (m : Quad) (n : Nat) (ts : List ℚ) (s r : OptState)
    (h : optStep m n ts s = .ok r) : m.value r.x < m.value s.x := by
  simp only [optStep] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i d hd
      split at h
      · contradiction
      · rename_i x hx
        split at h
        · cases h; exact armijo_descent m s.x d x (1/4) ts hx
        · contradiction

/-- Repeated L-BFGS with exact quadratic line search, followed by the same
Armijo and positive-curvature checks as the general finite trial step. -/
def optRunExact (m : Quad) (memory : Nat) (s : OptState) : Nat → OptState × Stop
  | 0 => (s,if m.grad s.x = (0,0) then .stationary else .exhausted)
  | n+1 =>
    if m.grad s.x = (0,0) then (s,.stationary) else
    match lbfgsDirection (m.grad s.x) s.history with
    | none => (s,.invalidHistory)
    | some d => match exactLine m s.x d with
      | none => (s,.nonPositiveCurvature)
      | some t => match optStep m memory [t] s with
        | .error e => (s,e)
        | .ok r => optRunExact m memory r n

theorem opt_run_nonincrease (m : Quad) (memory : Nat) (s : OptState) (n : Nat) :
    m.value (optRunExact m memory s n).1.x ≤ m.value s.x := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [optRunExact]
    split
    · exact le_rfl
    · split
      · exact le_rfl
      · split
        · exact le_rfl
        · rename_i d hd t ht
          split
          · exact le_rfl
          · rename_i r hr
            exact le_trans (ih r) (le_of_lt (opt_step_descent m memory [t] s r hr))

inductive CurvatureClass where
  | positiveDefinite | rankDeficient | negativeCurvature
  deriving DecidableEq, Repr

def classify (m : Sym2) : CurvatureClass :=
  if m.spd then .positiveDefinite else
  if m.a < 0 ∨ m.c < 0 ∨ m.det < 0 then .negativeCurvature else .rankDeficient

/-- Exact linear CG on a quadratic. A bounded trust radius is enforced by
rejecting an inadmissible full step, not by claiming an exact boundary solve. -/
structure CGState where
  x : V
  residual : V
  direction : V
  deriving DecidableEq, Repr

def cgInit (m : Quad) (x : V) : CGState :=
  let r := scale (-1) (m.grad x)
  ⟨x,r,r⟩

def cgStep (m : Quad) (origin : V) (radiusSq : ℚ) (s : CGState) : Except Stop CGState :=
  if s.residual = (0,0) then .error .stationary else
  let hd := m.hvp s.direction
  let curv := dot s.direction hd
  if curv ≤ 0 then .error .nonPositiveCurvature else
  let rr := normSq s.residual
  let alpha := rr/curv
  let x := add s.x (scale alpha s.direction)
  let r := sub s.residual (scale alpha hd)
  if radiusSq < 0 ∨ radiusSq < normSq (sub x origin) then .error .unresolved else
  .ok ⟨x,r,add r (scale (normSq r/rr) s.direction)⟩

theorem cg_step_radius (m : Quad) (o : V) (b : ℚ) (s t : CGState)
    (h : cgStep m o b s = .ok t) : normSq (sub t.x o) ≤ b := by
  simp only [cgStep] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i hbound
        cases h
        exact le_of_not_gt (fun hl => hbound (Or.inr hl))

theorem cg_init_residual (m : Quad) (x : V) : (cgInit m x).residual = scale (-1) (m.grad x) := rfl

theorem cg_step_residual (m : Quad) (o : V) (b : ℚ) (s t : CGState)
    (hs : s.residual = scale (-1) (m.grad s.x))
    (h : cgStep m o b s = .ok t) : t.residual = scale (-1) (m.grad t.x) := by
  simp only [cgStep] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · cases h
        rw [gradient_expansion]
        generalize normSq s.residual / dot s.direction (m.hvp s.direction) = alpha
        rw [hs]
        apply Prod.ext <;> simp only [sub,scale,add] <;> ring

theorem cg_step_value (m : Quad) (o : V) (b : ℚ) (s t : CGState)
    (hd : dot (m.grad s.x) s.direction = -normSq s.residual)
    (h : cgStep m o b s = .ok t) :
    m.value t.x = m.value s.x - normSq s.residual^2/(2*dot s.direction (m.hvp s.direction)) := by
  simp only [cgStep] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i hcurv
      split at h
      · contradiction
      · cases h
        rw [quadratic_expansion,hd]
        have hn : dot s.direction (m.hvp s.direction) ≠ 0 := ne_of_gt (lt_of_not_ge hcurv)
        field_simp [hn]
        ring

/-- A finite CG run stops on stationarity or any checked failure. No fake success
on budget exhaustion. -/
def cgRun (m : Quad) (o : V) (b : ℚ) (s : CGState) : Nat → CGState × Stop
  | 0 => (s,if s.residual = (0,0) then .stationary else .exhausted)
  | n+1 => match cgStep m o b s with
    | .error e => (s,e)
    | .ok t => cgRun m o b t n

/-- Exact standard-normal Hamiltonian leapfrog (unit mass). -/
structure Phase where
  q : ℚ
  p : ℚ
  deriving DecidableEq, Repr

def energy (s : Phase) : ℚ := (s.q^2+s.p^2)/2
def flip (s : Phase) : Phase := ⟨s.q,-s.p⟩
def leap (h : ℚ) (s : Phase) : Phase :=
  let p := s.p-h*s.q/2
  let q := s.q+h*p
  ⟨q,p-h*q/2⟩

theorem leap_inverse (h : ℚ) (s : Phase) : leap (-h) (leap h s) = s := by
  rcases s with ⟨q,p⟩
  simp only [leap,Phase.mk.injEq]
  constructor <;> ring

theorem leap_flip (h : ℚ) (s : Phase) : flip (leap h (flip s)) = leap (-h) s := by
  rcases s with ⟨q,p⟩
  simp only [flip,leap,Phase.mk.injEq]
  constructor <;> ring

def uturn (l r : Phase) : Bool := decide ((r.q-l.q)*l.p < 0 ∨ (r.q-l.q)*r.p < 0)

structure Tree where
  left : Phase
  right : Phase
  eligible : List Phase
  visited : List Phase
  stopped : Bool
  divergent : Bool
  deriving DecidableEq, Repr

def leaf (h cutoff divergence : ℚ) (s : Phase) : Tree :=
  let z := leap h s
  let bad := decide (divergence < energy z)
  ⟨z,z,if !bad && decide (energy z ≤ cutoff) then [z] else [],[z],bad,bad⟩

def join (a b : Tree) : Tree :=
  ⟨a.left,b.right,a.eligible++b.eligible,a.visited++b.visited,
   a.stopped || b.stopped || uturn a.left b.right,a.divergent || b.divergent⟩

/-- Recursive slice-tree construction with an explicit internal stop policy.
The signed step controls direction. This is a deterministic tree diagnostic;
its terminal rank selector is not asserted to be an invariant NUTS kernel. -/
def buildTree (h cutoff divergence : ℚ) (s : Phase) : Nat → Tree
  | 0 => leaf h cutoff divergence s
  | n+1 =>
    let a := buildTree h cutoff divergence s n
    if a.stopped then a else
    let b := buildTree h cutoff divergence (if h < 0 then a.left else a.right) n
    if h < 0 then join b a else join a b

theorem leaf_eligible (h c d : ℚ) (s x : Phase) (hm : x ∈ (leaf h c d s).eligible) :
    energy x ≤ c ∧ energy x ≤ d := by
  simp only [leaf] at hm
  split at hm
  · rename_i hg
    simp only [List.mem_singleton] at hm
    subst x
    have hb := Bool.and_eq_true_iff.mp hg
    exact ⟨of_decide_eq_true hb.2,le_of_not_gt (by simpa using hb.1)⟩
  · simp at hm

theorem tree_eligible (h c d : ℚ) (s x : Phase) (n : Nat)
    (hm : x ∈ (buildTree h c d s n).eligible) : energy x ≤ c ∧ energy x ≤ d := by
  induction n generalizing s with
  | zero => exact leaf_eligible h c d s x hm
  | succ n ih =>
    simp only [buildTree] at hm
    split at hm
    · exact ih s hm
    · split at hm <;> simp only [join,List.mem_append] at hm
      · exact hm.elim (fun h => ih _ h) (fun h => ih _ h)
      · exact hm.elim (fun h => ih _ h) (fun h => ih _ h)

/-- Expand by successive doubling, discarding an internally stopped subtree.
Each direction is a logical tape value; exhaustion stops at the supplied cap. -/
def expand (step cutoff divergence : ℚ) (tree : Tree) (depth : Nat) : List Bool → Tree
  | [] => tree
  | forward::dirs =>
    if tree.stopped then tree else
    let h := if forward then step else -step
    let b := buildTree h cutoff divergence (if forward then tree.right else tree.left) depth
    if b.stopped then {tree with stopped := true, divergent := b.divergent,visited := tree.visited++b.visited}
    else expand step cutoff divergence (if forward then join tree b else join b tree) (depth+1) dirs

def dynamicTree (step cutoff divergence : ℚ) (s : Phase) (dirs : List Bool) : Option Tree :=
  if step ≤ 0 ∨ cutoff < energy s ∨ divergence < cutoff ∨ 12 < dirs.length then none else
  some (expand step cutoff divergence ⟨s,s,[s],[s],false,false⟩ 0 dirs)

theorem expand_eligible (step c d : ℚ) (t : Tree) (depth : Nat) (dirs : List Bool)
    (ht : ∀ x ∈ t.eligible, energy x ≤ c ∧ energy x ≤ d) :
    ∀ x ∈ (expand step c d t depth dirs).eligible, energy x ≤ c ∧ energy x ≤ d := by
  induction dirs generalizing t depth with
  | nil => exact ht
  | cons forward dirs ih =>
    cases forward
    · simp only [expand, Bool.false_eq_true, ite_false]
      split
      · exact ht
      · split
        · exact ht
        · apply ih
          intro x hx
          simp only [join,List.mem_append] at hx
          exact hx.elim (tree_eligible _ _ _ _ x _) (ht x)
    · simp only [expand, ite_true]
      split
      · exact ht
      · split
        · exact ht
        · apply ih
          intro x hx
          simp only [join,List.mem_append] at hx
          exact hx.elim (ht x) (tree_eligible _ _ _ _ x _)

theorem dynamic_tree_eligible (step c d : ℚ) (s : Phase) (dirs : List Bool) (t : Tree)
    (h : dynamicTree step c d s dirs = some t) : ∀ x ∈ t.eligible, energy x ≤ c ∧ energy x ≤ d := by
  simp only [dynamicTree] at h
  split at h
  · contradiction
  · rename_i hbad
    cases h
    apply expand_eligible
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    have hc : energy s ≤ c := le_of_not_gt (fun he => hbad (Or.inr (Or.inl he)))
    have hd : c ≤ d := le_of_not_gt (fun he => hbad (Or.inr (Or.inr (Or.inl he))))
    exact ⟨hc,le_trans hc hd⟩

def selectTree (t : Tree) (rank : Nat) : Option Phase := t.eligible[rank]?

theorem select_tree_member (t : Tree) (rank : Nat) (x : Phase) (h : selectTree t rank = some x) :
    x ∈ t.eligible := List.mem_of_getElem? h

end AxiomInfer.PreRustReference

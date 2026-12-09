import AxiomInfer.MCMC.NUTS.NumericalTree
import AxiomInfer.MCMC.HMC.IntervalTrajectory
import Mathlib.Data.List.Induction

set_option autoImplicit false
namespace AxiomInfer.NUTS

open AxiomInfer.Numerics

/-- Ordered complete binary tree. Every merge retains the temporal order;
no leaf is silently discarded. Used for one NUTS doubling subtree. -/
inductive BinaryTree (S : Type*) where
  | leaf : S → BinaryTree S
  | branch : BinaryTree S → BinaryTree S → BinaryTree S
  deriving Repr

def BinaryTree.flatten {S : Type*} : BinaryTree S → List S
  | .leaf s => [s]
  | .branch l r => l.flatten ++ r.flatten

def BinaryTree.first {S : Type*} : BinaryTree S → S
  | .leaf s => s
  | .branch l _ => l.first

def BinaryTree.last {S : Type*} : BinaryTree S → S
  | .leaf s => s
  | .branch _ r => r.last

/-- Exact, complete trajectory for one doubling subtree, with exactly
2^depth leaves. Initial state is the first leaf, and every next leaf
is one application of the chosen directional integrator. -/
def buildTree {S : Type*} (step : S → S) : Nat → S → BinaryTree S
  | 0,s => .leaf s
  | n+1,s =>
    let l := buildTree step n s
    .branch l (buildTree step n (step l.last))

def advance {S : Type*} (step : S → S) : Nat → S → S
  | 0,s => s
  | n+1,s => advance step n (step s)

def orbit {S : Type*} (step : S → S) : Nat → S → List S
  | 0,_ => []
  | n+1,s => s :: orbit step n (step s)

theorem advance_add {S : Type*} (step : S → S) (n m : Nat) (s : S) :
    advance step (n+m) s = advance step m (advance step n s) := by
  induction n generalizing s with
  | zero => simp [advance]
  | succ n ih => rw [Nat.succ_add,advance,advance,ih]

theorem orbit_add {S : Type*} (step : S → S) (n m : Nat) (s : S) :
    orbit step (n+m) s = orbit step n s ++ orbit step m (advance step n s) := by
  induction n generalizing s with
  | zero => simp [orbit,advance]
  | succ n ih => rw [Nat.succ_add,orbit,orbit,advance,ih]; rfl

theorem advance_step {S : Type*} (step : S → S) (n : Nat) (s : S) :
    advance step n (step s) = step (advance step n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [advance,advance,ih]

theorem build_tree_first {S : Type*} (step : S → S) (n : Nat) (s : S) : (buildTree step n s).first = s := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem build_tree_after_last {S : Type*} (step : S → S) (n : Nat) (s : S) :
    step (buildTree step n s).last = advance step (2^n) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change step (buildTree step n (step (buildTree step n s).last)).last = _
    rw [ih,ih,pow_succ,Nat.mul_two,advance_add]

theorem build_tree_flatten {S : Type*} (step : S → S) (n : Nat) (s : S) :
    (buildTree step n s).flatten = orbit step (2^n) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (buildTree step n s).flatten ++ (buildTree step n (step (buildTree step n s).last)).flatten = _
    rw [ih,ih,build_tree_after_last step n s,pow_succ,Nat.mul_two,orbit_add]

theorem orbit_length {S : Type*} (step : S → S) (n : Nat) (s : S) : (orbit step n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [orbit,ih]

theorem build_tree_count {S : Type*} (step : S → S) (n : Nat) (s : S) :
    (buildTree step n s).flatten.length = 2^n := by
  rw [build_tree_flatten,orbit_length]

/-- Relations between numerical and real leaves lift structurally to the
same binary partition. This preserves the order of every internal subtree. -/
def TreeRel {S T : Type*} (R : S → T → Prop) : BinaryTree S → BinaryTree T → Prop
  | .leaf s,.leaf t => R s t
  | .branch sl sr,.branch tl tr => TreeRel R sl tl ∧ TreeRel R sr tr
  | _,_ => False

theorem tree_rel_last {S T : Type*} (R : S → T → Prop) (s : BinaryTree S) (t : BinaryTree T)
    (h : TreeRel R s t) : R s.last t.last := by
  induction s generalizing t with
  | leaf s => cases t <;> simp_all [TreeRel,BinaryTree.last]
  | branch l r il ir =>
    cases t with
    | leaf => exact False.elim h
    | branch tl tr => exact ir tr h.2

theorem tree_rel_first {S T : Type*} (R : S → T → Prop) (s : BinaryTree S) (t : BinaryTree T)
    (h : TreeRel R s t) : R s.first t.first := by
  induction s generalizing t with
  | leaf s => cases t <;> simp_all [TreeRel,BinaryTree.first]
  | branch l r il ir =>
    cases t with
    | leaf => exact False.elim h
    | branch tl tr => exact il tl h.1

theorem build_tree_rel {S T : Type*} (R : S → T → Prop) (stepS : S → S) (stepT : T → T)
    (hstep : ∀ s t, R s t → R (stepS s) (stepT t)) (n : Nat) (s : S) (t : T) (h : R s t) :
    TreeRel R (buildTree stepS n s) (buildTree stepT n t) := by
  induction n generalizing s t with
  | zero => exact h
  | succ n ih =>
    change TreeRel R (buildTree stepS n s) (buildTree stepT n t) ∧
      TreeRel R (buildTree stepS n (stepS (buildTree stepS n s).last))
        (buildTree stepT n (stepT (buildTree stepT n t).last))
    have hl := ih s t h
    exact ⟨hl,ih _ _ (hstep _ _ (tree_rel_last R _ _ hl))⟩

/-- All internal nodes in the exact ordered tree can be checked; the
predicate supplied later must include required cross-subtree tests. -/
def AllBranches {S : Type*} (valid : BinaryTree S → BinaryTree S → Prop) : BinaryTree S → Prop
  | .leaf _ => True
  | .branch l r => valid l r ∧ AllBranches valid l ∧ AllBranches valid r

/-- Short-circuit only on certified stop. An unresolved comparison may
not authorize a successful complete subtree. -/
def branchCheck {S : Type*} (test : BinaryTree S → BinaryTree S → StopDecision) : BinaryTree S → StopDecision
  | .leaf _ => .continue
  | .branch l r =>
    match branchCheck test l,branchCheck test r,test l r with
    | .continue,.continue,.continue => .continue
    | .stop,_,_ | _,.stop,_ | _,_,.stop => .stop
    | _,_,_ => .refine

theorem branch_check_continue {S : Type*} (test : BinaryTree S → BinaryTree S → StopDecision)
    (t : BinaryTree S) (h : branchCheck test t = .continue) :
    AllBranches (fun l r => test l r = .continue) t := by
  induction t with
  | leaf => trivial
  | branch l r il ir =>
    simp only [branchCheck] at h
    cases hl : branchCheck test l <;> cases hr : branchCheck test r <;>
      cases ht : test l r <;> simp [hl,hr,ht] at h
    exact ⟨ht,il hl,ir hr⟩

theorem branch_checks_refine {S T : Type*} (R : S → T → Prop)
    (test : BinaryTree S → BinaryTree S → StopDecision) (valid : BinaryTree T → BinaryTree T → Prop)
    (cert : ∀ l r lt rt, TreeRel R l lt → TreeRel R r rt → test l r = .continue → valid lt rt)
    (s : BinaryTree S) (t : BinaryTree T) (h : TreeRel R s t)
    (hc : AllBranches (fun l r => test l r = .continue) s) : AllBranches valid t := by
  induction s generalizing t with
  | leaf s => cases t <;> simp_all [TreeRel,AllBranches]
  | branch l r il ir =>
    cases t with
    | leaf => exact False.elim h
    | branch tl tr =>
      exact ⟨cert l r tl tr h.1 h.2 hc.1,il tl h.1 hc.2.1,ir tr h.2 hc.2.2⟩

/-- The actual interval leapfrog tree refines every leaf and every ordered
subtree of the real trajectory. This is not a stationary NUTS kernel yet:
root symmetry, doubling decisions, and candidate law still need proofs. -/
theorem box_tree_refines {d : Nat} (p n : Nat) (g v : HMC.RealVec d → HMC.RealVec d)
    (G V : HMC.BoxVec d → HMC.BoxVec d) (hg : HMC.BoxOracle g G) (hv : HMC.BoxOracle v V)
    (a : HMC.Phase (HMC.BoxVec d)) (z : HMC.Phase (HMC.RealVec d)) (ha : HMC.phaseContains a z) :
    TreeRel HMC.phaseContains (buildTree (HMC.boxLeapfrog p G V) n a)
      (buildTree (HMC.leapfrog g v) n z) :=
  build_tree_rel HMC.phaseContains _ _ (HMC.box_leapfrog_sound p g v G V hg hv) n a z ha

end AxiomInfer.NUTS

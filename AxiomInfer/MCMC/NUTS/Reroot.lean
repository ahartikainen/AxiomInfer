import AxiomInfer.Probability.FiniteKernel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators

set_option autoImplicit false
namespace AxiomInfer.NUTS

open AxiomInfer.Finite

/-- A sufficient balance contract for finite trajectory selection. It is
not a claim that the actual dynamic NUTS tree builder satisfies it. A
rooted tree law must put zero mass on a tree not containing its root,
and assigning a new root within the same tree must preserve its mass. -/
structure RerootLaw (S T : Type*) [Fintype S] [Fintype T] where
  member : T → S → Bool
  weight : S → ℝ
  rootMass : S → T → ℝ
  weight_nonneg : ∀ x, 0 ≤ weight x
  tree_positive : ∀ t, 0 < ∑ x, if member t x then weight x else 0
  root_nonneg : ∀ x t, 0 ≤ rootMass x t
  root_sum : ∀ x, (∑ t,rootMass x t) = 1
  root_support : ∀ x t, member t x = false → rootMass x t = 0
  reroot : ∀ x y t, member t x = true → member t y = true → rootMass x t = rootMass y t

noncomputable def treeWeight {S T : Type*} [Fintype S] [Fintype T] (law : RerootLaw S T)
    (t : T) : ℝ := ∑ y, if law.member t y then law.weight y else 0

noncomputable def treeSelect {S T : Type*} [Fintype S] [Fintype T] (law : RerootLaw S T)
    (t : T) (y : S) : ℝ := (if law.member t y then law.weight y else 0)/treeWeight law t

theorem tree_select_nonneg {S T : Type*} [Fintype S] [Fintype T] (law : RerootLaw S T) (t : T) (y : S) :
    0 ≤ treeSelect law t y := by
  apply div_nonneg _ (law.tree_positive t).le
  split <;> simp [law.weight_nonneg]

theorem tree_select_total {S T : Type*} [Fintype S] [Fintype T] (law : RerootLaw S T) (t : T) :
    (∑ y,treeSelect law t y) = 1 := by
  unfold treeSelect
  rw [← Finset.sum_div]
  exact div_self (law.tree_positive t).ne'

theorem tree_event_balance {S T : Type*} [Fintype S] [Fintype T] (law : RerootLaw S T) (t : T) (x y : S) :
    law.weight x * (law.rootMass x t * treeSelect law t y) =
    law.weight y * (law.rootMass y t * treeSelect law t x) := by
  cases hx : law.member t x <;> cases hy : law.member t y
  · simp [treeSelect,hx,hy]
  · simp [treeSelect,hx,hy,law.root_support x t hx]
  · simp [treeSelect,hx,hy,law.root_support y t hy]
  · simp only [treeSelect,hx,hy,if_true,law.reroot x y t hx hy]
    ring

noncomputable def rerootKernel {S T : Type*} [Fintype S] [Fintype T] (law : RerootLaw S T) : Kernel S where
  mass x y := ∑ t,law.rootMass x t*treeSelect law t y
  nonneg x y := Finset.sum_nonneg (fun t _ => mul_nonneg (law.root_nonneg x t) (tree_select_nonneg law t y))
  row_sum x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,tree_select_total,mul_one,law.root_sum]

theorem reroot_kernel_balance {S T : Type*} [Fintype S] [Fintype T] (law : RerootLaw S T) :
    DetailedBalance law.weight (rerootKernel law) := by
  intro x y
  change law.weight x*(∑ t,law.rootMass x t*treeSelect law t y) = law.weight y*(∑ t,law.rootMass y t*treeSelect law t x)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t _ => tree_event_balance law t x y)

theorem reroot_kernel_invariant {S T : Type*} [Fintype S] [Fintype T] (law : RerootLaw S T) :
    Invariant law.weight (rerootKernel law) := balance_implies_invariant _ _ (reroot_kernel_balance law)

/-- Executable rational certificate for a finite trajectory-family law.
This checks the entire finite table, rather than a few sampled roots. -/
def RerootValid {n m : Nat} (member : Fin m → Fin n → Bool) (w : Fin n → ℚ)
    (mass : Fin n → Fin m → ℚ) : Prop :=
  (∀ x, 0 ≤ w x) ∧
  (∀ t, 0 < ∑ x, if member t x then w x else 0) ∧
  (∀ x t, 0 ≤ mass x t) ∧
  (∀ x, (∑ t,mass x t) = 1) ∧
  (∀ x t, member t x = false → mass x t = 0) ∧
  (∀ x y t, member t x = true → member t y = true → mass x t = mass y t)

instance {n m : Nat} (member : Fin m → Fin n → Bool) (w : Fin n → ℚ)
    (mass : Fin n → Fin m → ℚ) : Decidable (RerootValid member w mass) := by
  unfold RerootValid
  infer_instance

def rerootCheck {n m : Nat} (member : Fin m → Fin n → Bool) (w : Fin n → ℚ)
    (mass : Fin n → Fin m → ℚ) : Bool := decide (RerootValid member w mass)

noncomputable def checkedRerootLaw {n m : Nat} (member : Fin m → Fin n → Bool) (w : Fin n → ℚ)
    (mass : Fin n → Fin m → ℚ) (h : rerootCheck member w mass = true) : RerootLaw (Fin n) (Fin m) := by
  have hv : RerootValid member w mass := of_decide_eq_true h
  rcases hv with ⟨hw,ht,hn,hs,hsp,hr⟩
  exact {
    member := member
    weight := fun x => (w x : ℝ)
    rootMass := fun x t => (mass x t : ℝ)
    weight_nonneg := fun x => by exact_mod_cast hw x
    tree_positive := fun t => by
      have hp : (0 : ℝ) < ((∑ x, if member t x then w x else 0 : ℚ) : ℝ) := by exact_mod_cast ht t
      push_cast at hp
      simpa only [apply_ite, Rat.cast_zero] using hp
    root_nonneg := fun x t => by exact_mod_cast hn x t
    root_sum := fun x => by
      have hp : ((∑ t,mass x t : ℚ) : ℝ) = 1 := by exact_mod_cast hs x
      push_cast at hp
      exact hp
    root_support := fun x t he => by exact_mod_cast hsp x t he
    reroot := fun x y t hx hy => by exact_mod_cast hr x y t hx hy
  }

theorem checked_reroot_invariant {n m : Nat} (member : Fin m → Fin n → Bool) (w : Fin n → ℚ)
    (mass : Fin n → Fin m → ℚ) (h : rerootCheck member w mass = true) :
    Invariant (fun x => (w x : ℝ)) (rerootKernel (checkedRerootLaw member w mass h)) :=
  reroot_kernel_invariant _

end AxiomInfer.NUTS

import AxiomInfer.MCMC.RMHMC.NumericalTrajectory
import AxiomInfer.MCMC.RMHMC.SoftAbsBox
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Pi

set_option autoImplicit false
namespace AxiomInfer.RMHMC
open AxiomInfer.Numerics AxiomInfer.HMC
open scoped NNReal BigOperators

/-- The box is closed, convex and nonempty even for dimension zero. -/
def rootDomain {d : Nat} (a : BoxVec d) : Set (Vec d) :=
  Set.Icc (fun i => (a i).lo) (fun i => (a i).hi)

theorem root_domain_mem {d : Nat} (a : BoxVec d) (x : Vec d) :
    x ∈ rootDomain a ↔ boxContains a x := by
  constructor
  · intro h i; exact ⟨h.1 i,h.2 i⟩
  · intro h; exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem root_domain_closed {d : Nat} (a : BoxVec d) : IsClosed (rootDomain a) := isClosed_Icc

theorem root_domain_convex {d : Nat} (a : BoxVec d) : Convex ℝ (rootDomain a) := convex_Icc _ _

theorem root_domain_nonempty {d : Nat} (a : BoxVec d) : (rootDomain a).Nonempty := by
  refine ⟨fun i => ((a i).lo : ℝ),?_⟩
  exact ⟨fun _ => le_rfl,fun i => by change ((a i).lo : ℝ) ≤ (a i).hi; exact_mod_cast (a i).ordered⟩

/-- Row sums of absolute Jacobian entries, valid in the sup norm. -/
def jacobianRowBound {d : Nat} (J : Fin d → Fin d → RatInterval) (i : Fin d) : ℚ :=
  ∑ j,maxAbsBox (J i j)

def localContractCheck {d : Nat} (domain image : BoxVec d) (J : Fin d → Fin d → RatInterval) (c : ℚ) : Bool :=
  decide (0 ≤ c ∧ c < 1 ∧ ∀ i, (domain i).lo ≤ (image i).lo ∧ (image i).hi ≤ (domain i).hi ∧ jacobianRowBound J i ≤ c)

theorem local_check_maps {d : Nat} (domain image : BoxVec d) (J : Fin d → Fin d → RatInterval) (c : ℚ)
    (F : Vec d → Vec d) (h : localContractCheck domain image J c = true)
    (himage : ∀ x ∈ rootDomain domain, boxContains image (F x)) : Set.MapsTo F (rootDomain domain) (rootDomain domain) := by
  have hh : 0 ≤ c ∧ c < 1 ∧ ∀ i, (domain i).lo ≤ (image i).lo ∧ (image i).hi ≤ (domain i).hi ∧ jacobianRowBound J i ≤ c := of_decide_eq_true h
  intro x hx
  apply (root_domain_mem _ _).2
  intro i
  have h1 : ((domain i).lo : ℝ) ≤ (image i).lo := by exact_mod_cast (hh.2.2 i).1
  have h2 : ((image i).hi : ℝ) ≤ (domain i).hi := by exact_mod_cast (hh.2.2 i).2.1
  exact ⟨h1.trans (himage x hx i).1,(himage x hx i).2.trans h2⟩

theorem derivative_coordinate_sum {d : Nat} (D : Vec d →L[ℝ] Vec d) (x : Vec d) (i : Fin d) :
    D x i = ∑ j, (D (Pi.single j (1 : ℝ))) i * x j := by
  have hx : (∑ j : Fin d, x j • Pi.single j (1 : ℝ)) = x := by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  conv_lhs => rw [← hx, map_sum]
  simp [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem jacobian_norm_bound {d : Nat} (D : Vec d →L[ℝ] Vec d) (J : Fin d → Fin d → RatInterval) (c : ℚ)
    (hc : 0 ≤ c) (hJ : ∀ i j, Contains (J i j).real (D (Pi.single j (1 : ℝ)) i))
    (hr : ∀ i, jacobianRowBound J i ≤ c) : ‖D‖ ≤ (c : ℝ) := by
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  apply D.opNorm_le_bound hc'
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Real.norm_eq_abs,derivative_coordinate_sum]
  calc
    _ ≤ ∑ j, |D (Pi.single j (1 : ℝ)) i * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (maxAbsBox (J i j) : ℝ)*‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hx : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      exact mul_le_mul (max_abs_box_sound _ _ (hJ i j)) hx (abs_nonneg _) ((abs_nonneg _).trans (max_abs_box_sound _ _ (hJ i j)))
    _ = (jacobianRowBound J i : ℝ)*‖x‖ := by simp [jacobianRowBound,Finset.sum_mul,Rat.cast_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr i) (norm_nonneg _)

/-- A successful numerical certificate proves contraction from actual
Jacobian enclosures, not an assumed contraction factor. The supplied
oracle must enclose the entire domain, not only its midpoint. -/
theorem local_check_root_exists_unique {d : Nat} (domain image : BoxVec d) (J : Fin d → Fin d → RatInterval)
    (c : ℚ) (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d)
    (h : localContractCheck domain image J c = true)
    (himage : ∀ x ∈ rootDomain domain, boxContains image (F x))
    (hderiv : ∀ x ∈ rootDomain domain, HasFDerivAt F (D x) x)
    (hJ : ∀ x ∈ rootDomain domain, ∀ i j, Contains (J i j).real (D x (Pi.single j (1 : ℝ)) i)) :
    ∃! y : {x // x ∈ rootDomain domain}, F y.val = y.val := by
  have hh : 0 ≤ c ∧ c < 1 ∧ ∀ i, (domain i).lo ≤ (image i).lo ∧ (image i).hi ≤ (domain i).hi ∧ jacobianRowBound J i ≤ c := of_decide_eq_true h
  have hc : (0 : ℝ) ≤ c := by exact_mod_cast hh.1
  let k : ℝ≥0 := ⟨c,hc⟩
  have hk : k < 1 := by
    change (c : ℝ) < 1
    exact_mod_cast hh.2.1
  have hm := local_check_maps domain image J c F h himage
  have hnorm (x : Vec d) (hx : x ∈ rootDomain domain) : ‖fderiv ℝ F x‖ ≤ (k : ℝ) := by
    rw [(hderiv x hx).fderiv]
    exact jacobian_norm_bound (D x) J c hh.1 (hJ x hx) (fun i => (hh.2.2 i).2.2)
  have hlip : LipschitzOnWith k F (rootDomain domain) :=
    (root_domain_convex domain).lipschitzOnWith_of_nnNorm_fderiv_le (fun x hx => (hderiv x hx).differentiableAt)
      (fun x hx => hnorm x hx)
  have hcontract : ContractingWith k (hm.restrict F _ _) := by
    refine ⟨hk,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact hlip.dist_le_mul x.val x.property y.val y.property
  obtain ⟨x,hx⟩ := root_domain_nonempty domain
  exact local_root_exists_unique F _ (root_domain_closed domain) hm k hcontract x hx

/-- Repeated image enclosures preserve every fixed point in the initial
box. This is a numerical Picard reference; failure does not certify
nonexistence. A separate local contraction check establishes a unique root. -/
def picardBox {d : Nat} (F : BoxVec d → Option (BoxVec d)) : Nat → BoxVec d → Option (BoxVec d)
  | 0,a => some a
  | n+1,a => do
    let b ← picardBox F n a
    F b

theorem picard_box_sound {d : Nat} (F : Vec d → Vec d) (B : BoxVec d → Option (BoxVec d))
    (hB : ∀ a b x, boxContains a x → B a = some b → boxContains b (F x))
    (root : Vec d) (hr : F root = root) (n : Nat) (a b : BoxVec d)
    (ha : boxContains a root) (hb : picardBox B n a = some b) : boxContains b root := by
  induction n generalizing b with
  | zero => have h : a = b := Option.some.inj hb; simpa [← h] using ha
  | succ n ih =>
    cases h : picardBox B n a with
    | none => simp [picardBox,h] at hb
    | some mid =>
      have hm := ih mid h
      have hf : B mid = some b := by simpa [picardBox,h] using hb
      simpa [hr] using hB mid b root hm hf

def certifiedPicard {d : Nat} (domain image : BoxVec d) (J : Fin d → Fin d → RatInterval) (c : ℚ)
    (F : BoxVec d → Option (BoxVec d)) (n : Nat) : Option (BoxVec d) :=
  if localContractCheck domain image J c then picardBox F n domain else none

theorem certified_picard_root {d : Nat} (domain image : BoxVec d) (J : Fin d → Fin d → RatInterval) (c : ℚ)
    (F : Vec d → Vec d) (D : Vec d → Vec d →L[ℝ] Vec d) (B : BoxVec d → Option (BoxVec d)) (n : Nat)
    (himage : ∀ x ∈ rootDomain domain, boxContains image (F x))
    (hderiv : ∀ x ∈ rootDomain domain, HasFDerivAt F (D x) x)
    (hJ : ∀ x ∈ rootDomain domain, ∀ i j, Contains (J i j).real (D x (Pi.single j (1 : ℝ)) i))
    (hB : ∀ a b x, boxContains a x → B a = some b → boxContains b (F x))
    (out : BoxVec d) (ho : certifiedPicard domain image J c B n = some out) :
    ∃! y : {x // x ∈ rootDomain domain}, F y.val = y.val ∧ boxContains out y.val := by
  by_cases h : localContractCheck domain image J c = true
  · have hb : picardBox B n domain = some out := by simpa [certifiedPicard,h] using ho
    obtain ⟨y,hy,hu⟩ := local_check_root_exists_unique domain image J c F D h himage hderiv hJ
    refine ⟨y,⟨hy,picard_box_sound F B hB y.val hy n domain out ((root_domain_mem _ _).1 y.property) hb⟩,?_⟩
    intro z hz
    exact hu z hz.1
  · simp [certifiedPicard,h] at ho

end AxiomInfer.RMHMC

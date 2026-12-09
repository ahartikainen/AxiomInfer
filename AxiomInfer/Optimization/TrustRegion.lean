import AxiomInfer.Optimization.CertifiedRun

set_option autoImplicit false
namespace AxiomInfer.Optimization

open AxiomInfer.Numerics

/-- Along the negative gradient ray, model decrease has the form
    a*t - b*t^2/2, with a = ||g||^2 and b = g^T H g.
    `cap` is a nonnegative certified feasible step-length cap. -/
def cauchyScale (a b cap : ℚ) : ℚ :=
  if 0 < b then min cap (a/b) else cap

def rayDecrease (a b t : ℚ) : ℚ := a*t-b*t^2/2

theorem cauchy_scale_feasible (a b cap : ℚ) (ha : 0 ≤ a) (hc : 0 ≤ cap) :
    0 ≤ cauchyScale a b cap ∧ cauchyScale a b cap ≤ cap := by
  unfold cauchyScale
  split
  · exact ⟨le_min hc (div_nonneg ha (le_of_lt ‹0 < b›)),min_le_left _ _⟩
  · exact ⟨hc,le_rfl⟩

/-- Exact rational Cauchy-ray maximizer, including negative curvature.
    This is not a claim that the full Newton-CG subproblem is solved. -/
theorem cauchy_scale_optimal (a b cap t : ℚ) (ha : 0 ≤ a) (hc : 0 ≤ cap)
    (ht : 0 ≤ t) (htc : t ≤ cap) : rayDecrease a b t ≤ rayDecrease a b (cauchyScale a b cap) := by
  unfold cauchyScale
  split
  next hb =>
    by_cases h : a/b ≤ cap
    · rw [min_eq_right h]
      have he : b*(a/b) = a := by field_simp
      have hs := mul_nonneg hb.le (sq_nonneg (t-a/b))
      have he' : b*(a/b)*(a/b) = a*(a/b) := by rw [he]
      have ht' : b*(a/b)*t = a*t := by rw [he]
      unfold rayDecrease
      nlinarith only [hs,he',ht']
    · have hcap : cap ≤ a/b := le_of_lt (lt_of_not_ge h)
      rw [min_eq_left hcap]
      have hbc : b*cap ≤ a := by have h' := (le_div_iff₀ hb).mp hcap; simpa [mul_comm] using h'
      have hs := mul_nonneg hb.le (sq_nonneg (cap-t))
      have hl := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr htc)
      unfold rayDecrease
      nlinarith only [hs,hl]
  next hb =>
    have hb' : b ≤ 0 := le_of_not_gt hb
    have hl := mul_nonneg ha (sub_nonneg.mpr htc)
    have hs := mul_nonneg (neg_nonneg.mpr hb') (mul_nonneg (sub_nonneg.mpr htc) (add_nonneg hc ht))
    unfold rayDecrease
    nlinarith only [hl,hs]

def squaredNormQ {d : Nat} (step : QPoint d) : ℚ := ∑ i, step i^2

theorem squared_norm_nonneg {d : Nat} (step : QPoint d) : 0 ≤ squaredNormQ step :=
  Finset.sum_nonneg fun i _ => sq_nonneg (step i)

def predictedBox (linear curvature : RatInterval) : RatInterval :=
  (linear.add (curvature.mul (RatInterval.point (1/2)))).neg

theorem predicted_box_sound (linear curvature : RatInterval) (l c : ℝ)
    (hl : Contains linear.real l) (hc : Contains curvature.real c) :
    Contains (predictedBox linear curvature).real (-(l+c/2)) := by
  have h := rat_point_sound (1/2 : ℚ)
  push_cast at h
  have hm := rat_mul_sound curvature (RatInterval.point (1/2)) c (1/2) hc h
  have ha := rat_neg_sound _ _ (rat_add_sound _ _ _ _ hl hm)
  unfold predictedBox
  convert ha using 1 <;> ring

/-- Check the radius and actual-to-predicted improvement without dividing
    by an uncertain predicted decrease. A success strictly improves the
    true objective, regardless of how the candidate was computed. -/
def trustCertificate (radius eta normSq : ℚ) (predicted old new : RatInterval) : Bool :=
  decide (0 < radius ∧ 0 < eta ∧ eta ≤ 1 ∧ 0 ≤ normSq ∧ normSq ≤ radius^2 ∧
    0 < predicted.lo ∧ ((RatInterval.point eta).mul predicted).hi ≤ (old.sub new).lo)

theorem trust_certificate_sound (radius eta normSq : ℚ) (predicted old new : RatInterval)
    (m f f' : ℝ) (hm : Contains predicted.real m) (hf : Contains old.real f) (hf' : Contains new.real f')
    (h : trustCertificate radius eta normSq predicted old new = true) :
    normSq ≤ radius^2 ∧ 0 < m ∧ (eta : ℝ)*m ≤ f-f' ∧ f' < f := by
  have hc : 0 < radius ∧ 0 < eta ∧ eta ≤ 1 ∧ 0 ≤ normSq ∧ normSq ≤ radius^2 ∧
    0 < predicted.lo ∧ ((RatInterval.point eta).mul predicted).hi ≤ (old.sub new).lo := of_decide_eq_true h
  obtain ⟨_,he,_,_,hr,hm0,hgap⟩ := hc
  have hm0' : (0 : ℝ) < (predicted.lo : ℝ) := by exact_mod_cast hm0
  have hm' : 0 < m := hm0'.trans_le hm.1
  have he' : (0 : ℝ) < (eta : ℝ) := by exact_mod_cast he
  have hg : (((RatInterval.point eta).mul predicted).hi : ℝ) ≤ ((old.sub new).lo : ℝ) := by exact_mod_cast hgap
  have hprod := rat_mul_sound (RatInterval.point eta) predicted (eta : ℝ) m (rat_point_sound eta) hm
  have hdiff := rat_sub_sound old new f f' hf hf'
  have hi : (eta : ℝ)*m ≤ f-f' := hprod.2.trans (hg.trans hdiff.1)
  exact ⟨hr,hm',hi,by linarith [mul_pos he' hm']⟩

/-- A bounded search over candidate steps (for example Newton-CG then a
    Cauchy fallback). No unverified step or convergence flag is returned. -/
def trustSearch {d : Nat} (radius eta : ℚ) (eval model : QPoint d → RatInterval) (x : QPoint d) :
    List (QPoint d) → Option (QPoint d)
  | [] => none
  | s::ss => if trustCertificate radius eta (squaredNormQ s) (model s) (eval x) (eval (move x s 1))
      then some s else trustSearch radius eta eval model x ss

theorem trust_search_member {d : Nat} (radius eta : ℚ) (eval model : QPoint d → RatInterval)
    (x : QPoint d) (ss : List (QPoint d)) (s : QPoint d) (h : trustSearch radius eta eval model x ss = some s) :
    s ∈ ss ∧ trustCertificate radius eta (squaredNormQ s) (model s) (eval x) (eval (move x s 1)) = true := by
  induction ss with
  | nil => simp [trustSearch] at h
  | cons a as ih =>
    by_cases ha : trustCertificate radius eta (squaredNormQ a) (model a) (eval x) (eval (move x a 1)) = true
    · have he : a = s := by simpa [trustSearch,ha] using h
      subst s
      exact ⟨List.mem_cons_self,ha⟩
    · have hh : trustSearch radius eta eval model x as = some s := by simpa [trustSearch,ha] using h
      exact ⟨List.mem_cons_of_mem _ (ih hh).1,(ih hh).2⟩

theorem trust_search_descent {d : Nat} (radius eta : ℚ) (eval model : QPoint d → RatInterval)
    (f : RVec d → ℝ) (m : QPoint d → ℝ) (x : QPoint d) (ss : List (QPoint d)) (s : QPoint d)
    (hf : ∀ q, Contains (eval q).real (f (asReal q))) (hm : ∀ q, Contains (model q).real (m q))
    (h : trustSearch radius eta eval model x ss = some s) :
    squaredNormQ s ≤ radius^2 ∧ f (asReal (move x s 1)) < f (asReal x) := by
  have hc := trust_certificate_sound radius eta (squaredNormQ s) (model s) (eval x) (eval (move x s 1))
    (m s) (f (asReal x)) (f (asReal (move x s 1))) (hm s) (hf x) (hf _) (trust_search_member radius eta eval model x ss s h).2
  exact ⟨hc.1,hc.2.2.2⟩

end AxiomInfer.Optimization

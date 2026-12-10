import AxiomInfer.SMC.StageResolution

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.SMC
open AxiomInfer.Numerics Filter
open scoped Topology BigOperators

/-- Certify a strict real comparison. An overlapping pair does not
select a branch. Equality belongs to the false branch, but can require
an exact certificate; shrinking intervals alone need not resolve ties. -/
def strictBoxChoice (a b : RatInterval) : Option Bool :=
  if a.hi < b.lo then some true else if b.hi ≤ a.lo then some false else none

theorem strict_box_choice_sound (a b : RatInterval) (x y : ℝ)
    (ha : Contains a.real x) (hb : Contains b.real y) (c : Bool)
    (hc : strictBoxChoice a b = some c) : (c = true ↔ x < y) := by
  unfold strictBoxChoice at hc
  split at hc
  · rename_i h
    have h' : (a.hi : ℝ) < (b.lo : ℝ) := by exact_mod_cast h
    have hxy := (ha.2.trans_lt h').trans_le hb.1
    have htrue : c = true := (Option.some.inj hc).symm
    simp [htrue,hxy]
  · split at hc
    · rename_i h
      have h' : (b.hi : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h
      have hyx := (hb.2.trans h').trans ha.1
      have hfalse : c = false := (Option.some.inj hc).symm
      simp [hfalse,not_lt_of_ge hyx]
    · contradiction

theorem strict_box_choice_eventually_true (a b : Nat → RatInterval) (x y : ℝ)
    (ha : ResamplingTightens a x) (hb : ResamplingTightens b y) (h : x < y) :
    ∀ᶠ p in atTop, strictBoxChoice (a p) (b p) = some true := by
  filter_upwards [ha.2.eventually_lt hb.1 h] with p hp
  have hq : (a p).hi < (b p).lo := by exact_mod_cast hp
  simp [strictBoxChoice,hq]

theorem strict_box_choice_eventually_false (a b : Nat → RatInterval) (x y : ℝ)
    (ha : ResamplingTightens a x) (hb : ResamplingTightens b y) (h : y < x) :
    ∀ᶠ p in atTop, strictBoxChoice (a p) (b p) = some false := by
  filter_upwards [hb.2.eventually_lt ha.1 h] with p hp
  have hq : (b p).hi < (a p).lo := by exact_mod_cast hp
  have hn : ¬ (a p).hi < (b p).lo := not_lt_of_ge ((b p).ordered.trans (hq.le.trans (a p).ordered))
  simp [strictBoxChoice,hn,hq.le]

/-- ESS threshold without division: (sum weights)^2 < threshold * sum
squared weights. For nonnegative weights of positive total this is
exactly ESS < threshold. Zero total is dealt with by the stage itself. -/
def essBoxChoice (p n : Nat) (threshold : ℚ) (w : Fin n → RatInterval) : Option Bool :=
  let total := vectorSum p n w
  let squares := vectorSum p n (fun i => (w i).mul (w i))
  strictBoxChoice (total.mul total) ((RatInterval.point threshold).mul squares)

def essBelow {n : Nat} (threshold : ℚ) (w : Fin n → ℝ) : Prop :=
  (∑ i,w i)*(∑ i,w i) < (threshold : ℝ)*(∑ i,w i*w i)

theorem ess_box_choice_sound (p n : Nat) (threshold : ℚ) (b : Fin n → RatInterval)
    (w : Fin n → ℝ) (hw : ∀ i, Contains (b i).real (w i)) (c : Bool)
    (hc : essBoxChoice p n threshold b = some c) : (c = true ↔ essBelow threshold w) := by
  have hsum := vector_sum_sound p n b w hw
  have hsq := vector_sum_sound p n (fun i => (b i).mul (b i)) (fun i => w i*w i)
    (fun i => rat_mul_sound _ _ _ _ (hw i) (hw i))
  exact strict_box_choice_sound _ _ _ _ (rat_mul_sound _ _ _ _ hsum hsum)
    (rat_mul_sound _ _ _ _ (rat_point_sound threshold) hsq) c hc

theorem ess_below_iff_ratio {n : Nat} (threshold : ℚ) (w : Fin n → ℝ)
    (h : 0 < ∑ i,w i*w i) :
    essBelow threshold w ↔ ((∑ i,w i)*(∑ i,w i))/(∑ i,w i*w i) < (threshold : ℝ) := by
  exact (div_lt_iff₀ h).symm

theorem ess_box_choice_eventually (n : Nat) (threshold : ℚ) (b : Nat → Fin n → RatInterval)
    (w : Fin n → ℝ) (hb : ∀ i, ResamplingTightens (fun p => b p i) (w i))
    (hne : (∑ i,w i)*(∑ i,w i) ≠ (threshold : ℝ)*(∑ i,w i*w i)) :
    ∀ᶠ p in atTop, (essBoxChoice p n threshold (b p)).isSome = true := by
  have ht := vector_sum_tightens n b w hb
  have hs := vector_sum_tightens n (fun p i => (b p i).mul (b p i)) (fun i => w i*w i)
    (fun i => resampling_product_tightens _ _ _ _ (hb i) (hb i))
  have hconst : ResamplingTightens (fun _ => RatInterval.point threshold) (threshold : ℝ) := by
    simp [ResamplingTightens,RatInterval.point]
  have hl := resampling_product_tightens _ _ _ _ ht ht
  have hr := resampling_product_tightens _ _ _ _ hconst hs
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [strict_box_choice_eventually_true _ _ _ _ hl hr h] with p hp
    simpa [essBoxChoice,hp]
  · filter_upwards [strict_box_choice_eventually_false _ _ _ _ hl hr h] with p hp
    simpa [essBoxChoice,hp]

end AxiomInfer.SMC

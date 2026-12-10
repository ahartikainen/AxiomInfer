import AxiomInfer.Variational.RawBatch

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AxiomInfer.Variational
open AxiomInfer.Probability AxiomInfer.Numerics
open scoped BigOperators

/-- The trial cap, batch size and dimension are fixed across all precision
attempts. Each enclosure corresponds to the original indexed source draw. -/
abbrev RawBatchBoxes (n d t : Nat) := Fin n → Fin d → Fin t → GaussianDraw RatInterval

def boxBatchDraws {n d t : Nat} (b : RawBatchBoxes n d t) : DrawBatch RatInterval n d :=
  fun j i => List.ofFn (b j i)

theorem box_batch_draws_sound {n d t : Nat} (b : RawBatchBoxes n d t) (x : RawBatch n d t)
    (h : ∀ j i k, GaussianDrawContains (b j i k) (rawDraw (x j i k))) :
    ∀ j i, List.Forall₂ GaussianDrawContains (boxBatchDraws b j i) (rawBatchDraws x j i) := by
  have listSound : ∀ (m : Nat) (a : Fin m → GaussianDraw RatInterval) (r : Fin m → GaussianDraw ℝ),
      (∀ k, GaussianDrawContains (a k) (r k)) → List.Forall₂ GaussianDrawContains (List.ofFn a) (List.ofFn r) := by
    intro m
    induction m with
    | zero => intro a r ha; simp [List.ofFn_zero]
    | succ m ih =>
      intro a r ha
      rw [List.ofFn_succ,List.ofFn_succ]
      exact .cons (ha 0) (ih (fun k => a k.succ) (fun k => r k.succ) (fun k => ha k.succ))
  intro j i
  exact listSound t (b j i) (fun k => rawDraw (x j i k)) (h j i)

structure ADVIPrecision where
  bits : Nat
  terms : Nat
  parts : Nat
  sqrtFuel : Nat
  deriving DecidableEq, Repr

/-- The state and source indices do not advance on numerical failure.
The outer none means no certified result; some (p, none) means genuine
exhaustion of the fixed Gaussian trial tape, not a rejected update. -/
def searchADVIPrecision {S : Type*} (attempt : ADVIPrecision → Option (Option S)) :
    List ADVIPrecision → Option (ADVIPrecision × Option S)
  | [] => none
  | p::ps => match attempt p with
    | none => searchADVIPrecision attempt ps
    | some out => some (p,out)

theorem advi_precision_witness {S : Type*} (attempt : ADVIPrecision → Option (Option S))
    (ps : List ADVIPrecision) (p : ADVIPrecision) (out : Option S)
    (h : searchADVIPrecision attempt ps = some (p,out)) : p ∈ ps ∧ attempt p = some out := by
  induction ps with
  | nil => simp [searchADVIPrecision] at h
  | cons q qs ih =>
    cases ha : attempt q with
    | none =>
      obtain ⟨hm,he⟩ := ih (by simpa [searchADVIPrecision,ha] using h)
      exact ⟨List.mem_cons_of_mem q hm,he⟩
    | some y =>
      have he : q = p ∧ y = out := by simpa [searchADVIPrecision,ha] using h
      obtain ⟨hq,hy⟩ := he
      subst q; subst y
      exact ⟨List.mem_cons_self,ha⟩

theorem advi_precision_none {S : Type*} (attempt : ADVIPrecision → Option (Option S))
    (ps : List ADVIPrecision) : searchADVIPrecision attempt ps = none ↔ ∀ p ∈ ps, attempt p = none := by
  induction ps with
  | nil => simp [searchADVIPrecision]
  | cons p ps ih =>
    cases h : attempt p <;> simp [searchADVIPrecision,h,ih]

theorem advi_precision_finite {S : Type*} (attempt : ADVIPrecision → Option (Option S))
    (schedule : Nat → ADVIPrecision) (h : ∃ k, (attempt (schedule k)).isSome) :
    ∃ k, (searchADVIPrecision attempt (List.ofFn (fun i : Fin (k+1) => schedule i))).isSome := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  cases he : searchADVIPrecision attempt (List.ofFn (fun i : Fin (k+1) => schedule i)) with
  | some _ => simp
  | none =>
    have hm : schedule k ∈ List.ofFn (fun i : Fin (k+1) => schedule i) := by
      rw [List.mem_ofFn]
      exact ⟨⟨k,Nat.lt_succ_self k⟩,rfl⟩
    rw [(advi_precision_none _ _).mp he _ hm] at hk
    simp at hk

def rawMeanFieldSearch {n d t : Nat} (eta tol : ℚ) (s : MeanFieldState d)
    (G : ADVIPrecision → Box d → Box d) (b : ADVIPrecision → RawBatchBoxes n d t)
    (ps : List ADVIPrecision) : Option (ADVIPrecision × Option (MeanFieldState d)) :=
  searchADVIPrecision (fun p => generatedMeanField p.bits p.terms p.parts p.sqrtFuel eta tol s (G p) (boxBatchDraws (b p))) ps

def rawFullRankSearch {n d t : Nat} (eta tol : ℚ) (s : FullRankState d)
    (G : ADVIPrecision → Box d → Box d) (b : ADVIPrecision → RawBatchBoxes n d t)
    (ps : List ADVIPrecision) : Option (ADVIPrecision × Option (FullRankState d)) :=
  searchADVIPrecision (fun p => generatedFullRank p.bits p.terms p.parts p.sqrtFuel eta tol s (G p) (boxBatchDraws (b p))) ps

/-- Every returned iterate is within the requested per-coordinate error of
the ideal update at the same input parameter and same complete raw batch. -/
theorem raw_mean_field_search_sound {n d t : Nat} (eta tol : ℚ) (s : MeanFieldState d)
    (G : ADVIPrecision → Box d → Box d) (g : Vec d → Vec d)
    (b : ADVIPrecision → RawBatchBoxes n d t) (x : RawBatch n d t)
    (hv : ∀ j i k, HMC.ValidGaussianDraw (rawDraw (x j i k)))
    (hb : ∀ p j i k, GaussianDrawContains (b p j i k) (rawDraw (x j i k)))
    (hg : ∀ p, HMC.BoxOracle g (G p)) (ps : List ADVIPrecision) (p : ADVIPrecision) (out : MeanFieldState d)
    (h : rawMeanFieldSearch eta tol s G b ps = some (p,some out)) :
    x ∈ rawBatchSuccess n d t ∧ 0 < n ∧
      (∀ i, |(out.location i : ℝ)-((s.location i : ℝ)+(eta : ℝ)*((∑ j,mfLocation s g (rawBatchValues x j) i)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) ∧
      (∀ i, |(out.logScale i : ℝ)-((s.logScale i : ℝ)+(eta : ℝ)*((∑ j,mfScale s g (rawBatchValues x j) i)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) := by
  classical
  unfold rawMeanFieldSearch at h
  obtain ⟨_,ha⟩ := advi_precision_witness _ _ _ _ h
  change generatedADVIStep p.terms p.parts p.sqrtFuel (fun s z => meanFieldStep p.bits p.terms p.parts eta tol s z (G p))
    s (boxBatchDraws (b p)) = some (some out) at ha
  obtain ⟨noise,z,hz,hn,hs⟩ := generated_advi_success _ _ _ _ _ _ _ _ (box_batch_draws_sound (b p) x (hb p)) ha
  rw [raw_batch_ideal_eq x hv] at hz
  split at hz
  next hx =>
    have he := Option.some.inj hz
    subst z
    exact ⟨hx,mean_field_step_sound _ _ _ _ _ _ _ _ _ _ _ hn (hg p) hs⟩
  next => contradiction

theorem raw_full_rank_search_sound {n d t : Nat} (eta tol : ℚ) (s : FullRankState d)
    (G : ADVIPrecision → Box d → Box d) (g : Vec d → Vec d)
    (b : ADVIPrecision → RawBatchBoxes n d t) (x : RawBatch n d t)
    (hv : ∀ j i k, HMC.ValidGaussianDraw (rawDraw (x j i k)))
    (hb : ∀ p j i k, GaussianDrawContains (b p j i k) (rawDraw (x j i k)))
    (hg : ∀ p, HMC.BoxOracle g (G p)) (ps : List ADVIPrecision) (p : ADVIPrecision) (out : FullRankState d)
    (h : rawFullRankSearch eta tol s G b ps = some (p,some out)) :
    x ∈ rawBatchSuccess n d t ∧ 0 < n ∧
      (∀ i, |(out.location i : ℝ)-((s.location i : ℝ)+(eta : ℝ)*((∑ j,frLocation s g (rawBatchValues x j) i)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) ∧
      (∀ i, |(out.logDiagonal i : ℝ)-((s.logDiagonal i : ℝ)+(eta : ℝ)*((∑ j,frScale s g (rawBatchValues x j) i)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) ∧
      (∀ i k, |(out.strictLower i k : ℝ)-((s.strictLower i k : ℝ)+(eta : ℝ)*((∑ j,frLower s g (rawBatchValues x j) i k)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) := by
  classical
  unfold rawFullRankSearch at h
  obtain ⟨_,ha⟩ := advi_precision_witness _ _ _ _ h
  change generatedADVIStep p.terms p.parts p.sqrtFuel (fun s z => fullRankStep p.bits p.terms p.parts eta tol s z (G p))
    s (boxBatchDraws (b p)) = some (some out) at ha
  obtain ⟨noise,z,hz,hn,hs⟩ := generated_advi_success _ _ _ _ _ _ _ _ (box_batch_draws_sound (b p) x (hb p)) ha
  rw [raw_batch_ideal_eq x hv] at hz
  split at hz
  next hx =>
    have he := Option.some.inj hz
    subst z
    exact ⟨hx,full_rank_step_sound _ _ _ _ _ _ _ _ _ _ _ hn (hg p) hs⟩
  next => contradiction

/-- Genuine exhaustion is certified independently of the variational
parameter and of whether a numerical attempt happened to resolve. -/
theorem raw_advi_search_exhaustion {S : Type*} {n d t : Nat}
    (step : ADVIPrecision → S → (Fin n → Box d) → Option S) (s : S)
    (b : ADVIPrecision → RawBatchBoxes n d t) (x : RawBatch n d t)
    (hv : ∀ j i k, HMC.ValidGaussianDraw (rawDraw (x j i k)))
    (hb : ∀ p j i k, GaussianDrawContains (b p j i k) (rawDraw (x j i k)))
    (ps : List ADVIPrecision) (p : ADVIPrecision)
    (h : searchADVIPrecision (fun p => generatedADVIStep p.terms p.parts p.sqrtFuel (step p) s (boxBatchDraws (b p))) ps = some (p,none)) :
    x ∉ rawBatchSuccess n d t := by
  classical
  obtain ⟨_,ha⟩ := advi_precision_witness _ _ _ _ h
  have he := generated_advi_exhaustion _ _ _ _ _ _ _ (box_batch_draws_sound (b p) x (hb p)) ha
  rw [raw_batch_ideal_eq x hv] at he
  intro hx
  simp [hx] at he

end AxiomInfer.Variational

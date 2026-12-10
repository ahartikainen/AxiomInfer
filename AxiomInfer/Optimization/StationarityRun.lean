import AxiomInfer.Optimization.PrecisionProgress

set_option autoImplicit false
namespace AxiomInfer.Optimization
open AxiomInfer.Numerics Filter
open scoped Topology BigOperators

/-- Overlap the stationarity and progress regions: a certified coordinate
above half the target tolerance permits progress. Near zero, refine until
stationarity is certified rather than accepting arbitrarily small decreases. -/
def progressGate {d : Nat} (tol : ℚ) (g : IVec d) : Bool :=
  decide (0 < tol ∧ ∃ i, tol/2 < (g i).lo ∨ (g i).hi < -(tol/2))

theorem progress_gate_sound {d : Nat} (tol : ℚ) (boxes : IVec d) (g : RVec d)
    (hg : boxVectorContains boxes g) (h : progressGate tol boxes = true) :
    (tol : ℝ)^2/4 ≤ dotR g g := by
  obtain ⟨ht,i,hi⟩ := (of_decide_eq_true h : 0 < tol ∧ ∃ i, tol/2 < (boxes i).lo ∨ (boxes i).hi < -(tol/2))
  have htR : 0 < (tol : ℝ) := by exact_mod_cast ht
  have ha : (tol : ℝ)/2 ≤ |g i| := by
    rcases hi with hi | hi
    · have hlt : (tol : ℝ)/2 < ((boxes i).lo : ℝ) := by exact_mod_cast hi
      exact (hlt.le.trans (hg i).1).trans (le_abs_self _)
    · have hlt : ((boxes i).hi : ℝ) < -((tol : ℝ)/2) := by exact_mod_cast hi
      have hb := (hg i).2.trans hlt.le
      exact (show (tol : ℝ)/2 ≤ -g i by linarith).trans (neg_le_abs _)
  have hs := mul_self_le_mul_self (show 0 ≤ (tol : ℝ)/2 by positivity) ha
  rw [← abs_mul,abs_of_nonneg (mul_self_nonneg _)] at hs
  have hsum : g i * g i ≤ dotR g g := Finset.single_le_sum (fun j _ => mul_self_nonneg (g j)) (Finset.mem_univ i)
  nlinarith only [hs,hsum]

/-- A guarded step uses the existing certified safeguarded implementation.
It neither changes the current iterate on an unresolved certificate nor
allows arbitrarily small progress to consume the iteration budget. -/
def toleranceStep {d : Nat} (c : SafeguardedConfig) (eval : QPoint d → RatInterval)
    (grad : QPoint d → IVec d) (s : LBFGSState d) : StepResult d :=
  if stationary (grad s.position) c.tol then .stationary
  else if progressGate c.tol (grad s.position) then safeguardedLBFGS c eval grad s
  else .unresolved

theorem tolerance_step_stationary {d : Nat} (c : SafeguardedConfig)
    (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d) (s : LBFGSState d)
    (g : RVec d) (hg : boxVectorContains (grad s.position) g)
    (h : toleranceStep c eval grad s = .stationary) : ∀ i, |g i| ≤ (c.tol : ℝ) := by
  by_cases hs : stationary (grad s.position) c.tol = true
  · exact stationary_sound _ _ _ hg hs
  · by_cases hp : progressGate c.tol (grad s.position) = true
    · exact safeguarded_stationary c eval grad s g hg (by simpa [toleranceStep,hs,hp] using h)
    · simp [toleranceStep,hs,hp] at h

theorem tolerance_step_progress {d : Nat} (c : SafeguardedConfig)
    (eval : QPoint d → RatInterval) (grad : QPoint d → IVec d) (s out : LBFGSState d)
    (f : RVec d → ℝ) (g : QPoint d → RVec d)
    (hf : ∀ x, Contains (eval x).real (f (asReal x))) (hg : ∀ x, boxVectorContains (grad x) (g x))
    (hr : 0 < c.rate) (hr' : c.rate ≤ c.rescueStep/16)
    (hmodel : ∀ w : QPoint d, f (asReal (move s.position w (-c.rescueStep))) ≤ f (asReal s.position)-(c.rescueStep : ℝ)*dotR (g s.position) (asReal w)+
      (c.smoothness : ℝ)*(c.rescueStep : ℝ)^2*dotR (asReal w) (asReal w)/2)
    (h : toleranceStep c eval grad s = .progress out) :
    (c.rate : ℝ)*((c.tol : ℝ)^2/4) ≤ f (asReal s.position)-f (asReal out.position) := by
  by_cases hs : stationary (grad s.position) c.tol = true
  · simp [toleranceStep,hs] at h
  by_cases hp : progressGate c.tol (grad s.position) = true
  · have hh : safeguardedLBFGS c eval grad s = .progress out := by simpa [toleranceStep,hs,hp] using h
    have hb := progress_gate_sound c.tol (grad s.position) (g s.position) (hg _) hp
    have hd := (safeguarded_progress c eval grad s out f g hf hg hr' hmodel hh).2
    exact (mul_le_mul_of_nonneg_left hb (by exact_mod_cast hr.le : 0 ≤ (c.rate : ℝ))).trans hd
  · simp [toleranceStep,hs,hp] at h

/-- For gradients within half tolerance, tightening endpoints eventually
certify the full target tolerance, including exact threshold equality. -/
theorem small_stationary_eventually {d : Nat} (boxes : Nat → IVec d) (g : RVec d) (tol : ℚ)
    (ht : 0 < tol) (h : TighteningGradient boxes g) (hsmall : ∀ i, |g i| ≤ (tol : ℝ)/2) :
    ∀ᶠ n in atTop, stationary (boxes n) tol = true := by
  have htR : 0 < (tol : ℝ) := by exact_mod_cast ht
  have hcoord (i : Fin d) : ∀ᶠ n in atTop, -(tol : ℝ) < ((boxes n i).lo : ℝ) ∧ ((boxes n i).hi : ℝ) < (tol : ℝ) := by
    have hb := abs_le.mp (hsmall i)
    have hl := tendsto_const_nhds.eventually_lt (h i).1 (show -(tol : ℝ) < g i by linarith [hb.1])
    have hu := (h i).2.eventually_lt tendsto_const_nhds (show g i < (tol : ℝ) by linarith [hb.2])
    filter_upwards [hl,hu] with n hl hu using And.intro hl hu
  have hall := Filter.eventually_all.mpr hcoord
  filter_upwards [hall] with n hn
  apply decide_eq_true
  exact ⟨ht.le,fun i => ⟨by exact_mod_cast (hn i).1.le,by exact_mod_cast (hn i).2.le⟩⟩

/-- The gap between half and full tolerance makes the guarded step
conditionally total in the limit, even at the exact tolerance boundary. -/
theorem tolerance_step_eventually_resolves {d : Nat} (c : SafeguardedConfig)
    (eval : Nat → QPoint d → RatInterval) (grad : Nat → QPoint d → IVec d)
    (s : LBFGSState d) (g : RVec d) (h : TighteningGradient (fun n => grad n s.position) g)
    (ht : 0 < c.tol) (hL : 0 ≤ c.smoothness) (he : 0 < c.rescueStep)
    (hs : c.smoothness*c.rescueStep ≤ 1) :
    ∀ᶠ n in atTop, toleranceStep {c with bits := n} (eval n) (grad n) s ≠ .unresolved := by
  by_cases hsmall : ∀ i, |g i| ≤ (c.tol : ℝ)/2
  · filter_upwards [small_stationary_eventually _ g c.tol ht h hsmall] with n hn
    simp [toleranceStep,hn]
  · push Not at hsmall
    obtain ⟨i,hi⟩ := hsmall
    have hgate : ∀ᶠ n in atTop, progressGate c.tol (grad n s.position) = true := by
      by_cases hg : 0 ≤ g i
      · rw [abs_of_nonneg hg] at hi
        filter_upwards [tendsto_const_nhds.eventually_lt (h i).1 hi] with n hn
        apply decide_eq_true
        exact ⟨ht,i,Or.inl (by exact_mod_cast hn)⟩
      · rw [abs_of_nonpos (le_of_not_ge hg)] at hi
        have hi' : g i < -((c.tol : ℝ)/2) := by linarith
        filter_upwards [(h i).2.eventually_lt tendsto_const_nhds hi'] with n hn
        apply decide_eq_true
        exact ⟨ht,i,Or.inr (by exact_mod_cast hn)⟩
    filter_upwards [hgate,safeguarded_eventually_resolves c eval grad s g h ht hL he hs] with n hn hr
    by_cases hstat : stationary (grad n s.position) c.tol = true
    · simp [toleranceStep,hstat]
    · simpa [toleranceStep,hstat,hn] using hr

/-- Explicit terminal outcomes; only the stationary constructor certifies
termination at the requested tolerance. -/
inductive StationarityOutcome (d : Nat) where
  | stationary : LBFGSState d → StationarityOutcome d
  | unresolved : LBFGSState d → StationarityOutcome d
  | exhausted : LBFGSState d → StationarityOutcome d

def runStationarity {d : Nat} (step : Nat → LBFGSState d → StepResult d) :
    List (List Nat) → LBFGSState d → StationarityOutcome d
  | [], s => .exhausted s
  | ps::rest, s => match tryLBFGSPrecisions step s ps with
    | .stationary => .stationary s
    | .unresolved => .unresolved s
    | .progress t => runStationarity step rest t

theorem stationarity_run_sound {d : Nat} (step : Nat → LBFGSState d → StepResult d)
    (P : LBFGSState d → Prop) (hstep : ∀ p s, step p s = .stationary → P s)
    (budgets : List (List Nat)) (s t : LBFGSState d)
    (h : runStationarity step budgets s = .stationary t) : P t := by
  induction budgets generalizing s with
  | nil => simp [runStationarity] at h
  | cons ps rest ih =>
    cases hh : tryLBFGSPrecisions step s ps with
    | stationary =>
      have he : s = t := by simpa [runStationarity,hh] using h
      obtain ⟨p,_,hp⟩ := precision_result_witness step s ps .stationary (by intro h; contradiction) hh
      rw [← he]
      exact hstep p s hp
    | unresolved => simp [runStationarity,hh] at h
    | progress u => exact ih u (by simpa [runStationarity,hh] using h)

theorem stationarity_exhausted_budget {d : Nat} (step : Nat → LBFGSState d → StepResult d)
    (F : LBFGSState d → ℝ) (delta : ℝ) (hstep : ∀ p s t, step p s = .progress t → delta ≤ F s-F t)
    (budgets : List (List Nat)) (s t : LBFGSState d)
    (h : runStationarity step budgets s = .exhausted t) :
    (budgets.length : ℝ)*delta ≤ F s-F t := by
  induction budgets generalizing s with
  | nil =>
    have he : s = t := by simpa [runStationarity] using h
    simp [he]
  | cons ps rest ih =>
    cases hh : tryLBFGSPrecisions step s ps with
    | stationary => simp [runStationarity,hh] at h
    | unresolved => simp [runStationarity,hh] at h
    | progress u =>
      obtain ⟨p,_,hp⟩ := precision_result_witness step s ps (.progress u) (by intro h; contradiction) hh
      have hb := ih u (by simpa [runStationarity,hh] using h)
      have hd := hstep p s u hp
      simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul]
      linarith only [hb,hd]

/-- Construct a finite schedule of per-iterate precision prefixes; the
prefix may depend on the deterministic accepted path. No uniform oracle
rate or computable worst-case precision bound is assumed. -/
theorem stationarity_schedule_exists {d : Nat} (step : Nat → LBFGSState d → StepResult d)
    (hstep : ∀ s, ∃ ps, tryLBFGSPrecisions step s ps ≠ .unresolved)
    (n : Nat) (s : LBFGSState d) :
    ∃ budgets : List (List Nat), budgets.length = n ∧
      ∀ t, runStationarity step budgets s ≠ .unresolved t := by
  induction n generalizing s with
  | zero => exact ⟨[],rfl,by intro t h; contradiction⟩
  | succ n ih =>
    obtain ⟨ps,hp⟩ := hstep s
    cases hh : tryLBFGSPrecisions step s ps with
    | stationary =>
      refine ⟨ps::List.replicate n [],by simp,?_⟩
      intro t
      simp [runStationarity,hh]
    | unresolved => exact False.elim (hp hh)
    | progress u =>
      obtain ⟨rest,hn,hr⟩ := ih u
      exact ⟨ps::rest,by simp [hn],by intro t; simpa [runStationarity,hh] using hr t⟩

theorem stationarity_terminates {d : Nat} (step : Nat → LBFGSState d → StepResult d)
    (F : LBFGSState d → ℝ) (delta lower : ℝ)
    (hF : ∀ s, lower ≤ F s) (hprogress : ∀ p s t, step p s = .progress t → delta ≤ F s-F t)
    (hresolve : ∀ s, ∃ ps, tryLBFGSPrecisions step s ps ≠ .unresolved)
    (n : Nat) (s : LBFGSState d) (hbudget : F s-lower < (n : ℝ)*delta) :
    ∃ budgets t, budgets.length = n ∧ runStationarity step budgets s = .stationary t := by
  obtain ⟨budgets,hn,hr⟩ := stationarity_schedule_exists step hresolve n s
  cases hh : runStationarity step budgets s with
  | stationary t => exact ⟨budgets,t,hn,hh⟩
  | unresolved t => exact False.elim (hr t hh)
  | exhausted t =>
    have hb := stationarity_exhausted_budget step F delta hprogress budgets s t hh
    rw [hn] at hb
    exact False.elim (by linarith only [hb,hF t,hbudget])

/-- Complete certified optimization runner, under a sound tightening
oracle, uniform smoothness model, lower objective bound and positive
safeguard rate. A finite sufficient schedule exists and returns a point
with coordinatewise gradient at most tol. It is not a global-minimum or
unconditional finite-hardware termination claim. -/
theorem tolerance_run_terminates {d : Nat} (c : SafeguardedConfig)
    (eval : Nat → QPoint d → RatInterval) (grad : Nat → QPoint d → IVec d)
    (f : RVec d → ℝ) (g : QPoint d → RVec d) (lower : ℝ)
    (hf : ∀ p x, Contains (eval p x).real (f (asReal x))) (hg : ∀ p x, boxVectorContains (grad p x) (g x))
    (htight : ∀ x, TighteningGradient (fun p => grad p x) (g x))
    (hF : ∀ x, lower ≤ f (asReal x)) (ht : 0 < c.tol) (hr : 0 < c.rate) (hr' : c.rate ≤ c.rescueStep/16)
    (hL : 0 ≤ c.smoothness) (he : 0 < c.rescueStep) (hs : c.smoothness*c.rescueStep ≤ 1)
    (hmodel : ∀ x w : QPoint d, f (asReal (move x w (-c.rescueStep))) ≤ f (asReal x)-(c.rescueStep : ℝ)*dotR (g x) (asReal w)+
      (c.smoothness : ℝ)*(c.rescueStep : ℝ)^2*dotR (asReal w) (asReal w)/2)
    (n : Nat) (s : LBFGSState d)
    (hbudget : f (asReal s.position)-lower < (n : ℝ)*((c.rate : ℝ)*((c.tol : ℝ)^2/4))) :
    ∃ budgets t, budgets.length = n ∧
      runStationarity (fun p u => toleranceStep {c with bits := p} (eval p) (grad p) u) budgets s = .stationary t ∧
      ∀ i, |g t.position i| ≤ (c.tol : ℝ) := by
  let step := fun p u => toleranceStep {c with bits := p} (eval p) (grad p) u
  have hresolve : ∀ u, ∃ ps, tryLBFGSPrecisions step u ps ≠ .unresolved := by
    intro u
    obtain ⟨p,hp⟩ := (tolerance_step_eventually_resolves c eval grad u (g u.position) (htight _) ht hL he hs).exists
    exact ⟨List.range (p+1),fun hu => hp ((precision_unresolved_iff step u _).mp hu p (List.mem_range.mpr (Nat.lt_succ_self _)))⟩
  have hprogress : ∀ p u t, step p u = .progress t →
      (c.rate : ℝ)*((c.tol : ℝ)^2/4) ≤ f (asReal u.position)-f (asReal t.position) := by
    intro p u t hu
    exact tolerance_step_progress {c with bits := p} (eval p) (grad p) u t f g (hf p) (hg p) hr hr' (hmodel _) hu
  obtain ⟨budgets,t,hn,hh⟩ := stationarity_terminates step (fun u => f (asReal u.position))
    ((c.rate : ℝ)*((c.tol : ℝ)^2/4)) lower (fun u => hF _) hprogress hresolve n s hbudget
  exact ⟨budgets,t,hn,hh,stationarity_run_sound step (fun u => ∀ i, |g u.position i| ≤ (c.tol : ℝ))
    (fun p u hu => tolerance_step_stationary {c with bits := p} (eval p) (grad p) u (g u.position) (hg p _) hu) budgets s t hh⟩

end AxiomInfer.Optimization

import AxiomInfer.Variational.CertifiedEstimator
import AxiomInfer.MCMC.HMC.GeneratedMomentum

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.Variational
open AxiomInfer.Numerics
open scoped BigOperators

abbrev Point (d : Nat) := Fin d → ℚ

/-- Read a batch mean only when its coordinatewise numerical tolerance is
certified. The batch is all-or-nothing; no failed draw is discarded. -/
def batchReadout {d n : Nat} (p : Nat) (tol : ℚ) (gs : Fin n → Box d) : Option (Point d) :=
  HMC.gatherOptions (fun i => gradientMeanReadout p n (fun j => gs j i) tol)

def stochasticUpdate {d n : Nat} (p : Nat) (eta tol : ℚ) (x : Point d) (gs : Fin n → Box d) : Option (Point d) :=
  (batchReadout p tol gs).map (fun g i => x i+eta*g i)

theorem batch_readout_error {d n : Nat} (p : Nat) (tol : ℚ) (gs : Fin n → Box d) (g : Fin n → Vec d)
    (hg : ∀ j, HMC.boxContains (gs j) (g j)) (out : Point d) (h : batchReadout p tol gs = some out) :
    ∀ i, |(out i : ℝ)-(∑ j,g j i)/(n : ℝ)| ≤ tol := by
  intro i
  exact gradient_mean_readout_error p n _ _ (fun j => hg j i) tol (out i)
    ((HMC.gather_options_some _ out).mp h i)

theorem stochastic_update_error {d n : Nat} (p : Nat) (eta tol : ℚ) (x : Point d) (gs : Fin n → Box d)
    (g : Fin n → Vec d) (hg : ∀ j, HMC.boxContains (gs j) (g j)) (out : Point d)
    (h : stochasticUpdate p eta tol x gs = some out) :
    ∀ i, |(out i : ℝ)-((x i : ℝ)+(eta : ℝ)*((∑ j,g j i)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ) := by
  unfold stochasticUpdate at h
  cases hr : batchReadout p tol gs with
  | none => simp [hr] at h
  | some z =>
    simp [hr] at h
    rw [← h]
    intro i
    push_cast
    rw [show (x i : ℝ)+(eta : ℝ)*(z i : ℝ)-((x i : ℝ)+(eta : ℝ)*((∑ j,g j i)/(n : ℝ))) =
      (eta : ℝ)*((z i : ℝ)-(∑ j,g j i)/(n : ℝ)) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (batch_readout_error p tol gs g hg z hr i) (abs_nonneg _)

structure MeanFieldState (d : Nat) where
  location : Point d
  logScale : Point d

/-- A full stochastic ADVI step at a rational parameter point. Noise boxes
are the original draws, not regenerated when a certificate fails. -/
def meanFieldStep {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : MeanFieldState d)
    (noise : Fin n → Box d) (G : Box d → Box d) : Option (MeanFieldState d) := do
  if n = 0 then none else do
    let gs ← HMC.gatherOptions (fun j => meanFieldGradientBox p terms parts s.location s.logScale (noise j) G)
    let mu ← stochasticUpdate p eta tol s.location (fun j => (gs j).1)
    let ls ← stochasticUpdate p eta tol s.logScale (fun j => (gs j).2)
    return ⟨mu,ls⟩

noncomputable def mfLocation {d : Nat} (s : MeanFieldState d) (g : Vec d → Vec d) (e : Vec d) : Vec d :=
  g (meanFieldTheta (fun i => (s.location i : ℝ)) (fun i => (s.logScale i : ℝ)) e)

noncomputable def mfScale {d : Nat} (s : MeanFieldState d) (g : Vec d → Vec d) (e : Vec d) : Vec d :=
  fun i => mfLocation s g e i * Real.exp (s.logScale i : ℝ)*e i+1

theorem mean_field_step_sound {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s out : MeanFieldState d)
    (noise : Fin n → Box d) (G : Box d → Box d) (g : Vec d → Vec d) (e : Fin n → Vec d)
    (he : ∀ j, HMC.boxContains (noise j) (e j)) (hg : HMC.BoxOracle g G)
    (ho : meanFieldStep p terms parts eta tol s noise G = some out) :
    0 < n ∧ (∀ i, |(out.location i : ℝ)-((s.location i : ℝ)+(eta : ℝ)*((∑ j,mfLocation s g (e j) i)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) ∧
      (∀ i, |(out.logScale i : ℝ)-((s.logScale i : ℝ)+(eta : ℝ)*((∑ j,mfScale s g (e j) i)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) := by
  unfold meanFieldStep at ho
  split at ho
  next => simp at ho
  next hn =>
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    cases hs : HMC.gatherOptions (fun j => meanFieldGradientBox p terms parts s.location s.logScale (noise j) G) with
    | none => simp [hs] at ho
    | some gs =>
      have hgs := (HMC.gather_options_some _ gs).mp hs
      have hboxes (j : Fin n) := mean_field_gradient_box_sound p terms parts s.location s.logScale (noise j) G g (e j) (he j) hg (gs j) (hgs j)
      simp only [hs,Option.bind_some] at ho
      cases hm : stochasticUpdate p eta tol s.location (fun j => (gs j).1) with
      | none => simp [hm] at ho
      | some mu =>
        try simp only [hm,Option.bind_some] at ho
        cases hl : stochasticUpdate p eta tol s.logScale (fun j => (gs j).2) with
        | none => simp [hm,hl] at ho
        | some ls =>
          simp [hm,hl] at ho
          rw [← ho]
          exact ⟨hp,stochastic_update_error p eta tol s.location _ (fun j => mfLocation s g (e j)) (fun j => (hboxes j).1) mu hm,
            stochastic_update_error p eta tol s.logScale _ (fun j => mfScale s g (e j)) (fun j => (hboxes j).2) ls hl⟩

structure FullRankState (d : Nat) where
  location : Point d
  logDiagonal : Point d
  strictLower : Fin d → Point d

noncomputable def frLocation {d : Nat} (s : FullRankState d) (g : Vec d → Vec d) (e : Vec d) : Vec d :=
  g (fullRankTheta (fun i => (s.location i : ℝ)) (fun i => (s.logDiagonal i : ℝ)) e (fun i j => (s.strictLower i j : ℝ)))

noncomputable def frScale {d : Nat} (s : FullRankState d) (g : Vec d → Vec d) (e : Vec d) : Vec d :=
  fun i => frLocation s g e i * Real.exp (s.logDiagonal i : ℝ)*e i+1

noncomputable def frLower {d : Nat} (s : FullRankState d) (g : Vec d → Vec d) (e : Vec d) (i j : Fin d) : ℝ :=
  if j < i then frLocation s g e i * e j else 0

def fullRankStep {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : FullRankState d)
    (noise : Fin n → Box d) (G : Box d → Box d) : Option (FullRankState d) := do
  if n = 0 then none else do
    let gs ← HMC.gatherOptions (fun j => fullRankGradientBox p terms parts s.location s.logDiagonal s.strictLower (noise j) G)
    let mu ← stochasticUpdate p eta tol s.location (fun j => (gs j).location)
    let ls ← stochasticUpdate p eta tol s.logDiagonal (fun j => (gs j).logDiagonal)
    let low ← HMC.gatherOptions (fun i => stochasticUpdate p eta tol (s.strictLower i) (fun j => (gs j).strictLower i))
    return ⟨mu,ls,low⟩

theorem full_rank_step_sound {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s out : FullRankState d)
    (noise : Fin n → Box d) (G : Box d → Box d) (g : Vec d → Vec d) (e : Fin n → Vec d)
    (he : ∀ j, HMC.boxContains (noise j) (e j)) (hg : HMC.BoxOracle g G)
    (ho : fullRankStep p terms parts eta tol s noise G = some out) :
    0 < n ∧ (∀ i, |(out.location i : ℝ)-((s.location i : ℝ)+(eta : ℝ)*((∑ j,frLocation s g (e j) i)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) ∧
      (∀ i, |(out.logDiagonal i : ℝ)-((s.logDiagonal i : ℝ)+(eta : ℝ)*((∑ j,frScale s g (e j) i)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) ∧
      (∀ i k, |(out.strictLower i k : ℝ)-((s.strictLower i k : ℝ)+(eta : ℝ)*((∑ j,frLower s g (e j) i k)/(n : ℝ)))| ≤ |(eta : ℝ)| * (tol : ℝ)) := by
  unfold fullRankStep at ho
  split at ho
  next => simp at ho
  next hn =>
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    cases hs : HMC.gatherOptions (fun j => fullRankGradientBox p terms parts s.location s.logDiagonal s.strictLower (noise j) G) with
    | none => simp [hs] at ho
    | some gs =>
      have hgs := (HMC.gather_options_some _ gs).mp hs
      have hboxes (j : Fin n) := full_rank_gradient_box_sound p terms parts s.location s.logDiagonal s.strictLower (noise j) G g (e j) (he j) hg (gs j) (hgs j)
      simp only [hs,Option.bind_some] at ho
      cases hm : stochasticUpdate p eta tol s.location (fun j => (gs j).location) with
      | none => simp [hm] at ho
      | some mu =>
        try simp only [hm,Option.bind_some] at ho
        cases hl : stochasticUpdate p eta tol s.logDiagonal (fun j => (gs j).logDiagonal) with
        | none => simp [hm,hl] at ho
        | some ls =>
          try simp only [hl,Option.bind_some] at ho
          cases hk : HMC.gatherOptions (fun i => stochasticUpdate p eta tol (s.strictLower i) (fun j => (gs j).strictLower i)) with
          | none => simp [hm,hl,hk] at ho
          | some low =>
            simp [hm,hl,hk] at ho
            rw [← ho]
            exact ⟨hp,stochastic_update_error p eta tol s.location _ (fun j => frLocation s g (e j)) (fun j => (hboxes j).1) mu hm,
              stochastic_update_error p eta tol s.logDiagonal _ (fun j => frScale s g (e j)) (fun j => (hboxes j).2.1) ls hl,
              fun i k => stochastic_update_error p eta tol (s.strictLower i) _ (fun j => frLower s g (e j) i) (fun j l => (hboxes j).2.2 i l) (low i) ((HMC.gather_options_some _ low).mp hk i) k⟩

/-- A failed step invalidates the run, rather than conditioning the sample
law on a subset of successfully evaluated noises. A driver may refine
with the SAME noise stream and retry from the same input. -/
def stochasticRun {S N : Type*} (step : S → N → Option S) : List N → S → Option S
  | [], s => some s
  | noise::rest,s => (step s noise).bind (stochasticRun step rest)

inductive StochasticTrace {S N : Type*} (step : S → N → Option S) : List N → S → S → Prop
  | nil (s : S) : StochasticTrace step [] s s
  | cons (s next out : S) (noise : N) (rest : List N) : step s noise = some next →
      StochasticTrace step rest next out → StochasticTrace step (noise::rest) s out

theorem stochastic_run_trace {S N : Type*} (step : S → N → Option S) (noises : List N) (s out : S)
    (h : stochasticRun step noises s = some out) : StochasticTrace step noises s out := by
  induction noises generalizing s with
  | nil => simp [stochasticRun] at h; subst out; exact .nil s
  | cons noise rest ih =>
    rw [stochasticRun] at h
    cases hs : step s noise with
    | none => simp [hs] at h
    | some next => exact .cons s next out noise rest hs (ih next (by simpa [hs] using h))

end AxiomInfer.Variational

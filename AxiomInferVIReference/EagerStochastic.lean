import AxiomInfer.Variational.StochasticRun

set_option autoImplicit false
namespace AxiomInfer.VIReference
open AxiomInfer.Numerics AxiomInfer.Variational

/-- Materialize finite coordinates once. The array index carries its bound,
so neither a default value nor an unchecked index can enter a certificate.
The noinline boundary keeps the array construction outside the returned closure. -/
@[noinline] def freeze {A : Type*} {n : Nat} (f : Fin n → A) : Fin n → A :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simp [a])

@[simp]
theorem freeze_eq {A : Type*} {n : Nat} (f : Fin n → A) : freeze f = f := by
  funext i
  simp [freeze]

@[noinline] def freezeMatrix {A : Type*} {n m : Nat} (f : Fin n → Fin m → A) : Fin n → Fin m → A :=
  freeze (fun i => freeze (f i))

@[simp]
theorem freeze_matrix_eq {A : Type*} {n m : Nat} (f : Fin n → Fin m → A) :
    freezeMatrix f = f := by simp [freezeMatrix]

/-- Materialize the expensive optional computations before the success scan.
Use the original all-or-nothing collector on cached values and cache its output. -/
@[noinline] def eagerGather {A : Type*} {n : Nat} (f : Fin n → Option A) : Option (Fin n → A) :=
  (HMC.gatherOptions (freeze f)).map freeze

@[simp]
theorem eager_gather_eq {A : Type*} {n : Nat} (f : Fin n → Option A) :
    eagerGather f = HMC.gatherOptions f := by
  simp [eagerGather, show (freeze : (Fin n → A) → Fin n → A) = id by funext g; simp]

/-- The same certified exponential endpoints, evaluated once per coordinate. -/
def eagerScale {d : Nat} (logScale : Point d) (terms parts : Nat) : Option (Box d) :=
  eagerGather (fun i => expEnclose (logScale i) terms parts)

@[simp]
theorem eager_scale_eq {d : Nat} (s : Point d) (terms parts : Nat) :
    eagerScale s terms parts = scaleBoxes s terms parts := by
  simp only [eagerScale,eager_gather_eq]
  rfl

/-- Share the scale, affine point, model output and gradient coordinates;
no arithmetic operation, interval regridding or tolerance is changed. -/
def eagerMFGradient {d : Nat} (p terms parts : Nat) (mu s : Point d) (noise : Box d)
    (G : Box d → Box d) : Option (Box d × Box d) := do
  let sigma ← eagerScale s terms parts
  let theta := freeze (boxMeanField p (HMC.boxPoint mu) sigma noise)
  let g := freeze (G theta)
  return (g,freeze (logScaleGradient p g sigma noise))

@[simp]
theorem eager_mf_gradient_eq {d : Nat} (p terms parts : Nat) (mu s : Point d)
    (noise : Box d) (G : Box d → Box d) :
    eagerMFGradient p terms parts mu s noise G = meanFieldGradientBox p terms parts mu s noise G := by
  simp [eagerMFGradient,meanFieldGradientBox]

/-- Share the complete factor and gradient matrix as well as each vector. -/
def eagerFRGradient {d : Nat} (p terms parts : Nat) (mu s : Point d)
    (lower : Fin d → Point d) (noise : Box d) (G : Box d → Box d) :
    Option (FullRankGradient (Box d) (Fin d → Fin d → RatInterval)) := do
  let sigma ← eagerScale s terms parts
  let factor := freezeMatrix (factorBox sigma lower)
  let theta := freeze (boxAffine p (HMC.boxPoint mu) factor noise)
  let g := freeze (G theta)
  return ⟨g,freeze (logScaleGradient p g sigma noise),freezeMatrix (lowerGradientBox p g noise)⟩

@[simp]
theorem eager_fr_gradient_eq {d : Nat} (p terms parts : Nat) (mu s : Point d)
    (lower : Fin d → Point d) (noise : Box d) (G : Box d → Box d) :
    eagerFRGradient p terms parts mu s lower noise G = fullRankGradientBox p terms parts mu s lower noise G := by
  simp [eagerFRGradient,fullRankGradientBox]

def eagerReadout {d n : Nat} (p : Nat) (tol : ℚ) (gs : Fin n → Box d) : Option (Point d) :=
  eagerGather (fun i => gradientMeanReadout p n (fun j => gs j i) tol)

@[simp]
theorem eager_readout_eq {d n : Nat} (p : Nat) (tol : ℚ) (gs : Fin n → Box d) :
    eagerReadout p tol gs = batchReadout p tol gs := by simp [eagerReadout,batchReadout]

def eagerUpdate {d n : Nat} (p : Nat) (eta tol : ℚ) (x : Point d) (gs : Fin n → Box d) : Option (Point d) :=
  (eagerReadout p tol gs).map (fun g => freeze (fun i => x i+eta*g i))

@[simp]
theorem eager_update_eq {d n : Nat} (p : Nat) (eta tol : ℚ) (x : Point d) (gs : Fin n → Box d) :
    eagerUpdate p eta tol x gs = stochasticUpdate p eta tol x gs := by simp [eagerUpdate,stochasticUpdate]

/-- Eager implementation of the original all-or-nothing mean-field step. -/
@[noinline] def eagerMFStep {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : MeanFieldState d)
    (noise : Fin n → Box d) (G : Box d → Box d) : Option (MeanFieldState d) := do
  if n = 0 then none else do
    let gs ← eagerGather (fun j => eagerMFGradient p terms parts s.location s.logScale (freeze (noise j)) G)
    let mu ← eagerUpdate p eta tol s.location (fun j => (gs j).1)
    let ls ← eagerUpdate p eta tol s.logScale (fun j => (gs j).2)
    return ⟨mu,ls⟩

@[simp]
theorem eager_mf_step_eq {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : MeanFieldState d)
    (noise : Fin n → Box d) (G : Box d → Box d) :
    eagerMFStep p terms parts eta tol s noise G = meanFieldStep p terms parts eta tol s noise G := by
  simp [eagerMFStep,meanFieldStep]

/-- Eager implementation of the original all-or-nothing full-rank step. -/
@[noinline] def eagerFRStep {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : FullRankState d)
    (noise : Fin n → Box d) (G : Box d → Box d) : Option (FullRankState d) := do
  if n = 0 then none else do
    let gs ← eagerGather (fun j => eagerFRGradient p terms parts s.location s.logDiagonal s.strictLower (freeze (noise j)) G)
    let mu ← eagerUpdate p eta tol s.location (fun j => (gs j).location)
    let ls ← eagerUpdate p eta tol s.logDiagonal (fun j => (gs j).logDiagonal)
    let low ← eagerGather (fun i => eagerUpdate p eta tol (s.strictLower i) (fun j => (gs j).strictLower i))
    return ⟨mu,ls,low⟩

@[simp]
theorem eager_fr_step_eq {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : FullRankState d)
    (noise : Fin n → Box d) (G : Box d → Box d) :
    eagerFRStep p terms parts eta tol s noise G = fullRankStep p terms parts eta tol s noise G := by
  simp [eagerFRStep,fullRankStep]

/-- Extensional equality of every step implies equality of the entire run,
including the first failure and the empty schedule. -/
theorem run_equivalent {S N : Type*} (fast slow : S → N → Option S)
    (h : ∀ s n, fast s n = slow s n) (tape : List N) (s : S) :
    stochasticRun fast tape s = stochasticRun slow tape s := by
  have he : fast = slow := by funext x y; exact h x y
  rw [he]

theorem eager_mf_run_eq {d n : Nat} (p terms parts : Nat) (tol : ℚ) (s : MeanFieldState d)
    (noise : Fin n → Box d) (G : Box d → Box d) (etas : List ℚ) :
    stochasticRun (fun t eta => eagerMFStep p terms parts eta tol t noise G) etas s =
    stochasticRun (fun t eta => meanFieldStep p terms parts eta tol t noise G) etas s := by
  apply run_equivalent
  intros; simp

theorem eager_fr_run_eq {d n : Nat} (p terms parts : Nat) (tol : ℚ) (s : FullRankState d)
    (noise : Fin n → Box d) (G : Box d → Box d) (etas : List ℚ) :
    stochasticRun (fun t eta => eagerFRStep p terms parts eta tol t noise G) etas s =
    stochasticRun (fun t eta => fullRankStep p terms parts eta tol t noise G) etas s := by
  apply run_equivalent
  intros; simp
end AxiomInfer.VIReference

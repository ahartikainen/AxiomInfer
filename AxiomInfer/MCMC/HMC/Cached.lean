import AxiomInfer.MCMC.HMC.Leapfrog

set_option autoImplicit false

namespace AxiomInfer.HMC

/-- The state holds the current position/momentum, the exact half-kick at
that position, and the number of logical oracle calls charged so far. The
counter is an algorithmic cost model, not an observed native call count. -/
structure CachedPhase (V : Type*) where
  phase : Phase V
  cached : V
  evaluations : Nat

def cacheValid {V : Type*} (g : V → V) (s : CachedPhase V) : Prop :=
  s.cached = g s.phase.1

def initializeCache {V : Type*} (g : V → V) (z : Phase V) : CachedPhase V :=
  ⟨z, g z.1, 1⟩

/-- The same pure half-kick oracle is used throughout a trajectory. The new
value is computed once, used for the last kick, and retained for the next step. -/
def cachedStep {V : Type*} [AddCommGroup V] (g v : V → V)
    (s : CachedPhase V) : CachedPhase V :=
  let pHalf := s.phase.2 + s.cached
  let qNext := s.phase.1 + v pHalf
  let gNext := g qNext
  ⟨(qNext, pHalf + gNext), gNext, s.evaluations + 1⟩

theorem initialize_valid {V : Type*} (g : V → V) (z : Phase V) :
    cacheValid g (initializeCache g z) := rfl

theorem cached_step_valid {V : Type*} [AddCommGroup V] (g v : V → V)
    (s : CachedPhase V) : cacheValid g (cachedStep g v s) := rfl

theorem cached_step_eq {V : Type*} [AddCommGroup V] (g v : V → V)
    (s : CachedPhase V) (h : cacheValid g s) :
    (cachedStep g v s).phase = leapfrog g v s.phase := by
  have hc : s.cached = g s.phase.1 := h
  simp [cachedStep, leapfrog, kick, drift, hc]

def cachedIntegrate {V : Type*} [AddCommGroup V] (g v : V → V) :
    Nat → CachedPhase V → CachedPhase V
  | 0, s => s
  | n+1, s => cachedStep g v (cachedIntegrate g v n s)

theorem cached_integrate_valid {V : Type*} [AddCommGroup V] (g v : V → V)
    (n : Nat) (s : CachedPhase V) (h : cacheValid g s) :
    cacheValid g (cachedIntegrate g v n s) := by
  cases n with
  | zero => exact h
  | succ n => exact cached_step_valid g v _

theorem cached_integrate_eq {V : Type*} [AddCommGroup V] (g v : V → V)
    (n : Nat) (s : CachedPhase V) (h : cacheValid g s) :
    (cachedIntegrate g v n s).phase = integrate g v n s.phase := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cachedIntegrate, integrate]
    rw [cached_step_eq g v _ (cached_integrate_valid g v n s h), ih]

theorem cached_integrate_count {V : Type*} [AddCommGroup V] (g v : V → V)
    (n : Nat) (s : CachedPhase V) :
    (cachedIntegrate g v n s).evaluations = s.evaluations + n := by
  induction n with
  | zero => simp [cachedIntegrate]
  | succ n ih => simp only [cachedIntegrate, cachedStep, ih, Nat.add_assoc]

theorem initialized_integrate_count {V : Type*} [AddCommGroup V] (g v : V → V)
    (n : Nat) (z : Phase V) :
    (cachedIntegrate g v n (initializeCache g z)).evaluations = n + 1 := by
  rw [cached_integrate_count]
  simp [initializeCache, Nat.add_comm]

end AxiomInfer.HMC

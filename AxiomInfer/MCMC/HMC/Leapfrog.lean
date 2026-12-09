import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace AxiomInfer.HMC

abbrev Phase (V : Type*) := V × V

/-- Exact additive shears: for HMC use a half-gradient kick and a full
inverse-mass drift. These definitions are also the transition semantics
used for future executable refinement. -/
def kick {V : Type*} [AddCommGroup V] (g : V → V) (z : Phase V) : Phase V :=
  (z.1, z.2 + g z.1)

def drift {V : Type*} [AddCommGroup V] (v : V → V) (z : Phase V) : Phase V :=
  (z.1 + v z.2, z.2)

def flip {V : Type*} [AddCommGroup V] (z : Phase V) : Phase V := (z.1, -z.2)

def leapfrog {V : Type*} [AddCommGroup V] (g v : V → V) (z : Phase V) : Phase V :=
  kick g (drift v (kick g z))

theorem kick_inverse {V : Type*} [AddCommGroup V] (g : V → V) (z : Phase V) :
    kick (fun q => -g q) (kick g z) = z := by
  rcases z with ⟨q, p⟩
  simp [kick, add_assoc]

theorem drift_inverse {V : Type*} [AddCommGroup V] (v : V → V) (z : Phase V) :
    drift (fun p => -v p) (drift v z) = z := by
  rcases z with ⟨q, p⟩
  simp [drift, add_assoc]

theorem flip_involutive {V : Type*} [AddCommGroup V] (z : Phase V) : flip (flip z) = z := by
  rcases z with ⟨q, p⟩
  simp [flip]

theorem leapfrog_inverse {V : Type*} [AddCommGroup V] (g v : V → V) (z : Phase V) :
    leapfrog (fun q => -g q) (fun p => -v p) (leapfrog g v z) = z := by
  simp only [leapfrog, kick_inverse, drift_inverse]

theorem flip_kick {V : Type*} [AddCommGroup V] (g : V → V) (z : Phase V) :
    flip (kick g z) = kick (fun q => -g q) (flip z) := by
  rcases z with ⟨q, p⟩
  change (q, -(p + g q)) = (q, -p + -g q)
  congr 1
  abel

theorem flip_drift {V : Type*} [AddCommGroup V] (v : V → V)
    (odd : ∀ p, v (-p) = -v p) (z : Phase V) :
    flip (drift v z) = drift (fun p => -v p) (flip z) := by
  rcases z with ⟨q, p⟩
  simp [flip, drift, odd]

theorem flip_leapfrog {V : Type*} [AddCommGroup V] (g v : V → V)
    (odd : ∀ p, v (-p) = -v p) (z : Phase V) :
    flip (leapfrog g v z) = leapfrog (fun q => -g q) (fun p => -v p) (flip z) := by
  simp only [leapfrog, flip_kick, flip_drift v odd]

def integrate {V : Type*} [AddCommGroup V] (g v : V → V) : Nat → Phase V → Phase V
  | 0, z => z
  | n+1, z => leapfrog g v (integrate g v n z)

theorem integrate_reverse {V : Type*} [AddCommGroup V] (g v : V → V)
    (odd : ∀ p, v (-p) = -v p) (n : Nat) (z : Phase V) :
    flip (integrate g v n z) = integrate (fun q => -g q) (fun p => -v p) n (flip z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [integrate, flip_leapfrog g v odd, ih]

theorem integrate_commute {V : Type*} [AddCommGroup V] (g v : V → V)
    (n : Nat) (z : Phase V) :
    integrate g v n (leapfrog g v z) = leapfrog g v (integrate g v n z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [integrate, ih]

theorem integrate_inverse {V : Type*} [AddCommGroup V] (g v : V → V)
    (n : Nat) (z : Phase V) :
    integrate (fun q => -g q) (fun p => -v p) n (integrate g v n z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [integrate]
    -- Move the outer reverse step inside its own iteration, then cancel.
    rw [← integrate_commute (fun q => -g q) (fun p => -v p) n]
    rw [leapfrog_inverse, ih]

/-- Momentum flip makes the exact deterministic trajectory an involution.
This does not prove volume preservation or the full continuous HMC kernel. -/
theorem proposal_involutive {V : Type*} [AddCommGroup V] (g v : V → V)
    (odd : ∀ p, v (-p) = -v p) (n : Nat) (z : Phase V) :
    flip (integrate g v n (flip (integrate g v n z))) = z := by
  rw [integrate_reverse g v odd, flip_involutive, integrate_inverse]

end AxiomInfer.HMC

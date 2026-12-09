import AxiomInfer.MCMC.RMHMC.Specification
import AxiomInfer.MCMC.HMC.Leapfrog

set_option autoImplicit false
namespace AxiomInfer.RMHMC

/-- Generalized leapfrog for nonseparable Hamiltonians. The two implicit
roots must solve the actual equations and be unique on the specified
state space. Force is dH/dq, velocity is dH/dp (not negative gradient).
No volume preservation or derivative correctness is assumed by this
interface; those are separate obligations. -/
structure ImplicitOps (d : Nat) where
  force : Vec d → Vec d → Vec d
  velocity : Vec d → Vec d → Vec d
  kickRoot : ℝ → Vec d → Vec d → Vec d
  driftRoot : ℝ → Vec d → Vec d → Vec d
  kick_eq : ∀ eps q p i, kickRoot eps q p i = p i - eps/2 * force q (kickRoot eps q p) i
  kick_unique : ∀ eps q p r, (∀ i, r i = p i-eps/2*force q r i) → r = kickRoot eps q p
  drift_eq : ∀ eps q r i, driftRoot eps q r i = q i + eps/2 *
    (velocity q r i + velocity (driftRoot eps q r) r i)
  drift_unique : ∀ eps q r x, (∀ i, x i = q i + eps/2*(velocity q r i + velocity x r i)) →
    x = driftRoot eps q r

noncomputable def generalizedStep {d : Nat} (o : ImplicitOps d) (eps : ℝ)
    (z : HMC.Phase (Vec d)) : HMC.Phase (Vec d) :=
  let r := o.kickRoot eps z.1 z.2
  let q := o.driftRoot eps z.1 r
  (q,fun i => r i-eps/2*o.force q r i)

/-- The same intermediate momentum solves the reverse implicit kick. -/
theorem generalized_reverse_kick {d : Nat} (o : ImplicitOps d) (eps : ℝ) (z : HMC.Phase (Vec d)) :
    o.kickRoot (-eps) (generalizedStep o eps z).1 (generalizedStep o eps z).2 = o.kickRoot eps z.1 z.2 := by
  symm
  apply o.kick_unique
  intro i
  simp only [generalizedStep]
  ring

/-- The old position solves the reverse implicit position equation. -/
theorem generalized_reverse_drift {d : Nat} (o : ImplicitOps d) (eps : ℝ) (q r : Vec d) :
    o.driftRoot (-eps) (o.driftRoot eps q r) r = q := by
  symm
  apply o.drift_unique
  intro i
  rw [o.drift_eq eps q r i]
  ring

/-- Exact generalized leapfrog is time reversible when both implicit
solves are unique and exact. Merely small residuals do not satisfy this
claim. -/
theorem generalized_inverse {d : Nat} (o : ImplicitOps d) (eps : ℝ) (z : HMC.Phase (Vec d)) :
    generalizedStep o (-eps) (generalizedStep o eps z) = z := by
  unfold generalizedStep at ⊢
  have hk := generalized_reverse_kick o eps z
  unfold generalizedStep at hk
  dsimp only at hk ⊢
  rw [hk,generalized_reverse_drift]
  apply Prod.ext
  · rfl
  · funext i
    change o.kickRoot eps z.1 z.2 i - -eps/2*o.force z.1 (o.kickRoot eps z.1 z.2) i = z.2 i
    rw [o.kick_eq eps z.1 z.2 i]
    ring

/-- If the Hamiltonian is even in momentum, its force is even and its
velocity is odd. The stated parity is the exact property needed here;
proving it from the particular metric and derivatives is separate. -/
theorem generalized_flip_kick {d : Nat} (o : ImplicitOps d) (eps : ℝ) (q p : Vec d)
    (even : ∀ q p, o.force q (-p) = o.force q p) :
    o.kickRoot eps q (-p) = -o.kickRoot (-eps) q p := by
  symm
  apply o.kick_unique
  intro i
  rw [even]
  change -o.kickRoot (-eps) q p i = -p i-eps/2*o.force q (o.kickRoot (-eps) q p) i
  rw [o.kick_eq (-eps) q p i]
  ring

theorem generalized_flip_drift {d : Nat} (o : ImplicitOps d) (eps : ℝ) (q p : Vec d)
    (odd : ∀ q p, o.velocity q (-p) = -o.velocity q p) :
    o.driftRoot eps q (-p) = o.driftRoot (-eps) q p := by
  symm
  apply o.drift_unique
  intro i
  rw [odd,odd]
  change _ = q i+eps/2*(-o.velocity q p i + -o.velocity (o.driftRoot (-eps) q p) p i)
  rw [o.drift_eq (-eps) q p i]
  ring

theorem generalized_flip_step {d : Nat} (o : ImplicitOps d) (eps : ℝ) (z : HMC.Phase (Vec d))
    (even : ∀ q p, o.force q (-p) = o.force q p)
    (odd : ∀ q p, o.velocity q (-p) = -o.velocity q p) :
    HMC.flip (generalizedStep o eps (HMC.flip z)) = generalizedStep o (-eps) z := by
  unfold generalizedStep HMC.flip
  dsimp only
  rw [generalized_flip_kick o eps z.1 z.2 even,generalized_flip_drift o eps z.1 _ odd,even]
  apply Prod.ext
  · rfl
  · funext i
    change -(-o.kickRoot (-eps) z.1 z.2 i-eps/2*o.force _ _ i) = _
    ring

noncomputable def generalizedProposal {d : Nat} (o : ImplicitOps d) (eps : ℝ) (z : HMC.Phase (Vec d)) : HMC.Phase (Vec d) :=
  HMC.flip (generalizedStep o eps z)

theorem generalized_proposal_involutive {d : Nat} (o : ImplicitOps d) (eps : ℝ) (z : HMC.Phase (Vec d))
    (even : ∀ q p, o.force q (-p) = o.force q p)
    (odd : ∀ q p, o.velocity q (-p) = -o.velocity q p) :
    generalizedProposal o eps (generalizedProposal o eps z) = z := by
  unfold generalizedProposal
  rw [generalized_flip_step o eps _ even odd,generalized_inverse]

end AxiomInfer.RMHMC

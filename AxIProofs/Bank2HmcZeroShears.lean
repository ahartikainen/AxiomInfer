import AxiomInfer.MCMC.HMC.Leapfrog
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AxiomInfer.HMC



theorem bank2_hmc_zero_shears {X : Type*} [AddCommGroup X] (n : Nat) (z : Phase X) : integrate (fun _ => 0) (fun _ => 0) n z = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [integrate, ih]; simp [leapfrog,kick,drift]

end AxiomInfer.HMC

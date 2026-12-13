import AxiomInferL4Campaign.RawSource

set_option autoImplicit false
namespace AxiomInfer.Campaign
open AxiomInfer.Numerics AxiomInfer.Provider AxiomInfer.Probability AxiomInfer.HMC MeasureTheory Set Filter
open scoped ENNReal Topology

theorem uniform_cell_rank_iff (n : Nat) (u : ℝ) (k : Int) :
    uniformCellRank n u = k ↔ gridValue n k < u ∧ u ≤ gridValue n (k+1) := by
  have he : uniformCellRank n u = k ↔ ⌈u * gridScale n⌉ = k+1 := by
    unfold uniformCellRank
    omega
  rw [he,Int.ceil_eq_iff,gridValue,gridValue,div_lt_iff₀ (grid_scale_pos n),le_div_iff₀ (grid_scale_pos n)]
  push_cast
  ring_nf

theorem uniform_cell_mass (n : Nat) (k : Int) (hk : 0 ≤ k) (ht : k < (2 : Int)^n) :
    openUniform {u | uniformCellRank n u = k} = ENNReal.ofReal (1/gridScale n) := by
  have he : {u | uniformCellRank n u = k} = Ioc (gridValue n k) (gridValue n (k+1)) := by
    ext u
    exact uniform_cell_rank_iff n u k
  have hl : 0 ≤ gridValue n k := by
    have h : (0 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg h (grid_scale_pos n).le
  have hh : gridValue n (k+1) ≤ 1 := by
    have h : k+1 ≤ (2 : Int)^n := by omega
    apply (div_le_iff₀ (grid_scale_pos n)).mpr
    have hc : ((k+1 : Int) : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast h
    simpa [gridValue,gridScale] using hc
  have hs : Ioc (gridValue n k) (gridValue n (k+1)) ⊆ Ioc (0 : ℝ) 1 :=
    fun _ hu => ⟨hl.trans_lt hu.1,hu.2.trans hh⟩
  rw [he,openUniform,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hs,Real.volume_Ioc]
  congr 1
  simp [gridValue,add_div]

theorem grid_value_double (n : Nat) (k : Int) : gridValue (n+1) (2*k) = gridValue n k := by
  simp [gridValue,gridScale,pow_succ]
  field_simp

theorem uniform_rank_parent (n : Nat) (u : ℝ) :
    uniformCellRank (n+1) u / 2 = uniformCellRank n u := by
  let k := uniformCellRank (n+1) u
  have h := (uniform_cell_rank_iff (n+1) u k).mp rfl
  have h1 : 2*(k/2) ≤ k := by omega
  have h2 : k+1 ≤ 2*(k/2+1) := by omega
  have hl := grid_value_mono (n+1) h1
  have hh := grid_value_mono (n+1) h2
  rw [grid_value_double] at hl hh
  exact ((uniform_cell_rank_iff n u (k/2)).mpr ⟨hl.trans_lt h.1,h.2.trans hh⟩).symm

/-- Coherent rank prefixes imply a single next bit, not a resampled
uniform at each numerical precision. -/
theorem uniform_rank_child (n : Nat) (u : ℝ) :
    uniformCellRank (n+1) u = 2*uniformCellRank n u ∨
    uniformCellRank (n+1) u = 2*uniformCellRank n u+1 := by
  have hp := uniform_rank_parent n u
  omega

theorem finite_ofFn_forall₂ {A B : Type*} (R : A → B → Prop) (n : Nat) (a : Fin n → A) (b : Fin n → B)
    (h : ∀ i, R (a i) (b i)) : List.Forall₂ R (List.ofFn a) (List.ofFn b) := by
  induction n with
  | zero => simp [List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih (fun i => a i.succ) (fun i => b i.succ) (fun i => h i.succ))

/-- A finite collection of original uniforms supplies the actual vector
Gaussian evaluator with almost-sure tightening and strict comparisons.
This is the ideal product source; realization by native random bits is
still a separate obligation. -/
theorem raw_finite_vector_progress_ae (d k : Nat) (sign : Fin d → Fin k → Bool) :
    ∀ᵐ z : Fin d × Fin k → ℝ × ℝ ∂Measure.pi (fun _ : Fin d × Fin k => rawUniformPairLaw),
      GaussianVectorSeriesProgress
        (fun n => gaussianSeriesStandardBox n (fun i =>
          (List.ofFn (fun j : Fin k => fun p => rawDrawBox p (sign i j) (z (i,j)))).map (fun b => b n)))
        (generatedMomentum (fun _ : Fin d => 1) (fun i => List.ofFn (fun j : Fin k => rawDraw (sign i j) (z (i,j))))) := by
  have h : ∀ᵐ z : Fin d × Fin k → ℝ × ℝ ∂Measure.pi (fun _ : Fin d × Fin k => rawUniformPairLaw),
      ∀ a : Fin d × Fin k, GaussianDrawTightens (fun n => rawDrawBox n (sign a.1 a.2) (z a)) (rawDraw (sign a.1 a.2) (z a)) := by
    apply Filter.eventually_all.mpr
    intro a
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d × Fin k => rawUniformPairLaw) a).ae
      (raw_draw_tightening_ae (sign a.1 a.2))
  filter_upwards [h] with z hz
  apply gaussian_series_standard_box_progress
  intro i
  exact finite_ofFn_forall₂ _ k _ _ (fun j => hz (i,j))

end AxiomInfer.Campaign

import AxiomInferL4Campaign.Interval
import AxiomInferGaussianProvider.Vector
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
namespace AxiomInfer.Campaign
open AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.Provider AxiomInfer.Probability AxiomInfer.HMC MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Executable interval from an integer prefix. The corresponding ideal
source uses right-closed dyadic cells, so the endpoint 1 is represented
by the last valid prefix rather than an out-of-range word. -/
def uniformCell (n : Nat) (k : Int) : RatInterval :=
  (⟨k,k+1,by omega⟩ : GridInterval).toRat n

noncomputable def uniformCellRank (n : Nat) (u : ℝ) : Int := ⌈u * gridScale n⌉ - 1

noncomputable def uniformBox (n : Nat) (u : ℝ) : RatInterval := uniformCell n (uniformCellRank n u)

theorem uniform_cell_rank_measurable (n : Nat) : Measurable (uniformCellRank n) := by
  unfold uniformCellRank
  exact (Int.measurable_ceil.comp (measurable_id.mul_const _)).sub_const 1

theorem uniform_cell_rank_range (n : Nat) (u : ℝ) (hu : u ∈ Ioc 0 1) :
    0 ≤ uniformCellRank n u ∧ uniformCellRank n u < (2 : Int)^n := by
  have hpos : 0 < u * gridScale n := mul_pos hu.1 (grid_scale_pos n)
  have hle : u * gridScale n ≤ gridScale n := by
    simpa using mul_le_mul_of_nonneg_right hu.2 (grid_scale_pos n).le
  have h1 := Int.le_ceil (u * gridScale n)
  have h2 : ⌈u * gridScale n⌉ ≤ (2 : Int)^n := Int.ceil_le.mpr (by simpa [gridScale] using hle)
  have h3 : (0 : Int) < ⌈u * gridScale n⌉ := by exact_mod_cast hpos.trans_le h1
  unfold uniformCellRank
  omega

theorem uniform_box_sound (n : Nat) (u : ℝ) : Contains (uniformBox n u).real u := by
  apply grid_to_rat_sound
  have h1 := Int.ceil_lt_add_one (u * gridScale n)
  have h2 := Int.le_ceil (u * gridScale n)
  change gridValue n (uniformCellRank n u) ≤ u ∧ u ≤ gridValue n (uniformCellRank n u + 1)
  simp only [gridValue,uniformCellRank,Int.sub_add_cancel,Int.cast_sub,Int.cast_one]
  exact ⟨(div_le_iff₀ (grid_scale_pos n)).mpr (by linarith), (le_div_iff₀ (grid_scale_pos n)).mpr h2⟩

theorem uniform_cell_width (n : Nat) (k : Int) :
    ((uniformCell n k).hi : ℝ) - (uniformCell n k).lo = 1/(2:ℝ)^n := by
  simp [uniformCell,GridInterval.toRat,add_div]

theorem uniform_box_tightening (u : ℝ) : TighteningScalar (fun n => uniformBox n u) u := by
  have h1 : Tendsto (fun n : Nat => u-1/(2:ℝ)^n) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.sub grid_quantum_tends_zero
  have h2 : Tendsto (fun n : Nat => u+1/(2:ℝ)^n) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.add grid_quantum_tends_zero
  have hw (n : Nat) : ((uniformBox n u).hi : ℝ) - (uniformBox n u).lo = 1/(2:ℝ)^n :=
    uniform_cell_width _ _
  have hs (n : Nat) := uniform_box_sound n u
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    · intro n
      have hh := (hs n).2
      change u ≤ ((uniformBox n u).hi : ℝ) at hh
      linarith [hw n]
    · exact fun n => (hs n).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    · exact fun n => (hs n).2
    · intro n
      have hh := (hs n).1
      change ((uniformBox n u).lo : ℝ) ≤ u at hh
      linarith [hw n]

/-- The probability law of two independent ideal open uniforms. No claim
about pseudorandom independence is made by this mathematical source. -/
noncomputable def rawUniformPairLaw : Measure (ℝ × ℝ) := openUniform.prod openUniform

instance rawUniformPairProbability : IsProbabilityMeasure rawUniformPairLaw := by
  let := open_uniform_probability
  unfold rawUniformPairLaw
  infer_instance

theorem open_uniform_support_ae : ∀ᵐ u ∂openUniform, u ∈ Ioc 0 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem open_uniform_ne_ae (x : ℝ) : ∀ᵐ u ∂openUniform, u ≠ x := by
  unfold openUniform
  exact Measure.ae_ne _ _

/-- Equality in the Gaussian log-domain threshold is a null event. For
any proposal draw there is at most one acceptance draw on that boundary. -/
theorem raw_gaussian_nontie_ae : ∀ᵐ z ∂rawUniformPairLaw,
    z.1 ∈ Ioc 0 1 ∧ z.2 ∈ Ioc 0 1 ∧ Real.log z.2 ≠ -((exponentialDraw z.1-1)^2/2) := by
  let := open_uniform_probability
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [open_uniform_support_ae] with u hu
    filter_upwards [open_uniform_support_ae,open_uniform_ne_ae (Real.exp (-((exponentialDraw u-1)^2/2)))] with v hv hne
    refine ⟨hu,hv,?_⟩
    intro ht
    apply hne
    rw [← ht,Real.exp_log hv.1]
  · have hm : Measurable (fun z : ℝ × ℝ => -((exponentialDraw z.1-1)^2/2)) := by
      unfold exponentialDraw
      fun_prop
    have he : MeasurableSet {z : ℝ × ℝ | Real.log z.2 ≠ -((exponentialDraw z.1-1)^2/2)} :=
      (measurableSet_eq_fun (Real.measurable_log.comp measurable_snd) hm).compl
    exact ((measurableSet_Ioc.preimage (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))).inter
      ((measurableSet_Ioc.preimage (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))).inter he))

noncomputable def rawDraw (sign : Bool) (z : ℝ × ℝ) : GaussianDraw ℝ :=
  ⟨sign,z.1,z.2⟩

noncomputable def rawDrawBox (n : Nat) (sign : Bool) (z : ℝ × ℝ) : GaussianDraw RatInterval :=
  ⟨sign,uniformBox n z.1,uniformBox n z.2⟩

theorem raw_draw_box_sound (n : Nat) (sign : Bool) (z : ℝ × ℝ) :
    GaussianDrawContains (rawDrawBox n sign z) (rawDraw sign z) :=
  ⟨rfl,uniform_box_sound n z.1,uniform_box_sound n z.2⟩

theorem raw_draw_tightening_ae (sign : Bool) : ∀ᵐ z ∂rawUniformPairLaw,
    GaussianDrawTightens (fun n => rawDrawBox n sign z) (rawDraw sign z) := by
  filter_upwards [raw_gaussian_nontie_ae] with z hz
  exact ⟨fun _ => rfl,hz.1.1,hz.2.1.1,uniform_box_tightening z.1,uniform_box_tightening z.2,hz.2.2⟩

/-- Independent finite tapes inherit the no-tie and tightening property
coordinatewise. Signs may be fixed here; the conclusion holds for either
sign, so no additional tie assumption is required by the sign law. -/
theorem raw_finite_tape_tightening_ae (k : Nat) (sign : Fin k → Bool) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂Measure.pi (fun _ : Fin k => rawUniformPairLaw),
      ∀ j, GaussianDrawTightens (fun n => rawDrawBox n (sign j) (z j)) (rawDraw (sign j) (z j)) := by
  apply Filter.eventually_all.mpr
  intro j
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => rawUniformPairLaw) j).ae (raw_draw_tightening_ae (sign j))

end AxiomInfer.Campaign

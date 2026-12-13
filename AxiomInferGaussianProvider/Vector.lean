import AxiomInferGaussianProvider.Tape
import AxiomInfer.MCMC.HMC.GeneratedMomentum

set_option autoImplicit false
namespace AxiomInfer.Provider
open AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.Probability AxiomInfer.HMC Filter
open scoped Topology

/-- Unit variance needs no additional square-root approximation. All
coordinates must resolve, even when some exact coordinate exhausts. -/
def gaussianSeriesStandardBox {d : Nat} (terms : Nat)
    (draws : Fin d → List (GaussianDraw RatInterval)) : Option (Option (BoxVec d)) :=
  (gatherOptions (fun i => gaussianSeriesRunBox terms (draws i))).map gatherOptions

theorem gaussian_series_unit_momentum_eq {d : Nat} (rs : Fin d → List (GaussianDraw ℝ)) :
    generatedMomentum (fun _ => 1) rs = gatherOptions (fun i => gaussianRun (rs i)) := by
  unfold generatedMomentum
  congr 1
  funext i
  cases h : gaussianRun (rs i) <;> simp [scaledGaussian,h]

theorem gaussian_series_standard_box_sound {d : Nat} (terms : Nat)
    (bs : Fin d → List (GaussianDraw RatInterval)) (rs : Fin d → List (GaussianDraw ℝ))
    (hr : ∀ i, List.Forall₂ GaussianDrawContains (bs i) (rs i)) (out : Option (BoxVec d))
    (ho : gaussianSeriesStandardBox terms bs = some out) :
    Option.Rel boxContains out (generatedMomentum (fun _ => 1) rs) := by
  unfold gaussianSeriesStandardBox at ho
  rw [gaussian_series_unit_momentum_eq]
  cases hg : gatherOptions (fun i => gaussianSeriesRunBox terms (bs i)) with
  | none => simp [hg] at ho
  | some values =>
    simp [hg] at ho
    rw [← ho]
    exact gather_options_rel (fun a x => Contains a.real x) values _ (fun i =>
      gaussian_series_run_sound terms (bs i) (rs i) (hr i) (values i)
        ((gather_options_some _ values).mp hg i))

/-- Finite coordinate gathering preserves convergence to the exact
unit-momentum vector, or eventual genuine exhaustion. -/
def GaussianVectorSeriesProgress {d : Nat} (a : Nat → Option (Option (BoxVec d))) (r : Option (RealVec d)) : Prop :=
  match r with
  | none => ∀ᶠ n in atTop, a n = some none
  | some x => ∃ out : Nat → BoxVec d,
      (∀ᶠ n in atTop, a n = some (some (out n))) ∧ ∀ i, TighteningScalar (fun n => out n i) (x i)

theorem gaussian_series_standard_box_progress {d : Nat}
    (bs : Fin d → List (Nat → GaussianDraw RatInterval)) (rs : Fin d → List (GaussianDraw ℝ))
    (hr : ∀ i, List.Forall₂ GaussianDrawTightens (bs i) (rs i)) :
    GaussianVectorSeriesProgress (fun n => gaussianSeriesStandardBox n (fun i => (bs i).map (fun b => b n)))
      (generatedMomentum (fun _ => 1) rs) := by
  classical
  rw [gaussian_series_unit_momentum_eq]
  let f : Nat → Fin d → Option (Option RatInterval) := fun n i => gaussianSeriesRunBox n ((bs i).map (fun b => b n))
  let r : Fin d → Option ℝ := fun i => gaussianRun (rs i)
  have hp : ∀ i, GaussianSeriesProgress (fun n => f n i) (r i) :=
    fun i => gaussian_series_run_progress _ _ (hr i)
  have havail : ∀ᶠ n in atTop, ∀ i, (f n i).isSome := by
    apply Filter.eventually_all.mpr
    intro i
    have hi := hp i
    cases he : r i with
    | none =>
      rw [he] at hi
      filter_upwards [hi] with n hn
      simp [hn]
    | some x =>
      rw [he] at hi
      obtain ⟨out,ho,_⟩ := hi
      filter_upwards [ho] with n hn
      simp [hn]
  change GaussianVectorSeriesProgress (fun n => (gatherOptions (f n)).map gatherOptions) (gatherOptions r)
  cases hg : gatherOptions r with
  | none =>
    obtain ⟨i,hi⟩ := (gather_options_none r).mp hg
    have he := hp i
    rw [hi] at he
    change ∀ᶠ n in atTop, f n i = some none at he
    change ∀ᶠ n in atTop, (gatherOptions (f n)).map gatherOptions = some none
    filter_upwards [havail,he] with n hn hni
    let v : Fin d → Option RatInterval := fun j => (f n j).get (hn j)
    have hv : ∀ j, f n j = some (v j) := fun j => (Option.some_get (hn j)).symm
    have hvi : v i = none := Option.some.inj ((hv i).symm.trans hni)
    rw [(gather_options_some _ _).mpr hv,Option.map_some,(gather_options_none v).mpr ⟨i,hvi⟩]
  | some x =>
    have hx := (gather_options_some r x).mp hg
    have hcoord : ∀ i, ∃ out : Nat → RatInterval,
        (∀ᶠ n in atTop, f n i = some (some (out n))) ∧ TighteningScalar out (x i) := by
      intro i
      have he := hp i
      rw [hx i] at he
      exact he
    choose out hout ht using hcoord
    refine ⟨fun n i => out i n,?_,ht⟩
    filter_upwards [Filter.eventually_all.mpr hout] with n hn
    have h1 := (gather_options_some (f n) (fun i => some (out i n))).mpr hn
    have h2 := (gather_options_some (fun i => some (out i n)) (fun i => out i n)).mpr (fun _ => rfl)
    rw [h1,Option.map_some,h2]

end AxiomInfer.Provider

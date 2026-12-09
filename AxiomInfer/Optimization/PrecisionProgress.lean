import AxiomInfer.Optimization.SafeguardedLBFGS
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit false
namespace AxiomInfer.Optimization
open AxiomInfer.Numerics Filter
open scoped Topology BigOperators

/-- An oracle sequence with both rational endpoints converging to the
same true gradient. This is a semantic contract on increasing precision,
not an assertion that the current finite list always resolves. -/
def TighteningGradient {d : Nat} (boxes : Nat → IVec d) (g : RVec d) : Prop :=
  ∀ i, Tendsto (fun n => ((boxes n i).lo : ℝ)) atTop (𝓝 (g i)) ∧
       Tendsto (fun n => ((boxes n i).hi : ℝ)) atTop (𝓝 (g i))

theorem midpoint_tightens {d : Nat} (boxes : Nat → IVec d) (g : RVec d)
    (h : TighteningGradient boxes g) (i : Fin d) :
    Tendsto (fun n => ((boxes n i).midpoint : ℝ)) atTop (𝓝 (g i)) := by
  have hh := ((h i).1.add (h i).2).div_const 2
  convert hh using 1
  · funext n; simp [RatInterval.midpoint]
  · congr 1; ring

theorem point_boxes_tighten {d : Nat} (boxes : Nat → IVec d) (g : RVec d)
    (h : TighteningGradient boxes g) : TighteningGradient (fun n => pointBoxes (fun i => (boxes n i).midpoint)) g :=
  fun i => ⟨midpoint_tightens boxes g h i,midpoint_tightens boxes g h i⟩

/-- Product intervals, even when either factor straddles zero, converge
to the exact product as both endpoint enclosures tighten. -/
theorem product_endpoints_tighten (a b : Nat → RatInterval) (x y : ℝ)
    (al : Tendsto (fun n => ((a n).lo : ℝ)) atTop (𝓝 x)) (au : Tendsto (fun n => ((a n).hi : ℝ)) atTop (𝓝 x))
    (bl : Tendsto (fun n => ((b n).lo : ℝ)) atTop (𝓝 y)) (bu : Tendsto (fun n => ((b n).hi : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => (((a n).mul (b n)).lo : ℝ)) atTop (𝓝 (x*y)) ∧
    Tendsto (fun n => (((a n).mul (b n)).hi : ℝ)) atTop (𝓝 (x*y)) := by
  constructor
  · simpa only [RatInterval.mul,Rat.cast_min,Rat.cast_mul,min_self] using ((al.mul bl).min (al.mul bu)).min ((au.mul bl).min (au.mul bu))
  · simpa only [RatInterval.mul,Rat.cast_max,Rat.cast_mul,max_self] using ((al.mul bl).max (al.mul bu)).max ((au.mul bl).max (au.mul bu))

theorem exact_dot_tightens {d : Nat} (a b : Nat → IVec d) (x y : RVec d)
    (ha : TighteningGradient a x) (hb : TighteningGradient b y) :
    Tendsto (fun n => ((exactDotBox (a n) (b n)).lo : ℝ)) atTop (𝓝 (dotR x y)) ∧
    Tendsto (fun n => ((exactDotBox (a n) (b n)).hi : ℝ)) atTop (𝓝 (dotR x y)) := by
  have hh (i : Fin d) := product_endpoints_tighten (fun n => a n i) (fun n => b n i) (x i) (y i) (ha i).1 (ha i).2 (hb i).1 (hb i).2
  constructor
  · simpa only [exactDotBox,dotR,Rat.cast_sum] using tendsto_finsetSum Finset.univ (fun i _ => (hh i).1)
  · simpa only [exactDotBox,dotR,Rat.cast_sum] using tendsto_finsetSum Finset.univ (fun i _ => (hh i).2)

/-- Every nonzero gradient eventually passes the exact rational rescue
certificate if all interval endpoints converge. There is no relative
error assumption on individual coordinates, so exact zero components
are permitted. This discharges the finite-width progress condition
under a genuine oracle convergence contract. -/
theorem exact_rescue_eventually {d : Nat} (L eta : ℚ) (boxes : Nat → IVec d) (g : RVec d) (x : QPoint d)
    (h : TighteningGradient boxes g) (hn : g ≠ 0) (hL : 0 ≤ L) (he : 0 < eta) (hs : L*eta ≤ 1) :
    ∀ᶠ n in atTop, ∃ out, exactRescue L eta (boxes n) x = some out := by
  let w : Nat → QPoint d := fun n i => (boxes n i).midpoint
  let N := dotR g g
  have hN : 0 < N := dotR_self_positive g hn
  have hw := point_boxes_tighten boxes g h
  have hnorm := (exact_dot_tightens (fun n => pointBoxes (w n)) (fun n => pointBoxes (w n)) g g hw hw).1
  have hnorm' : Tendsto (fun n => (squaredNormQ (w n) : ℝ)) atTop (𝓝 N) := by
    simpa only [exact_dot_point,RatInterval.point,← pow_two,squaredNormQ,N] using hnorm
  have hdir := (exact_dot_tightens boxes (fun n => pointBoxes (w n)) g g h hw).1
  have hupper := (exact_dot_tightens boxes boxes g g h h).2
  have hnpos : ∀ᶠ n in atTop, (0:ℝ) < (squaredNormQ (w n) : ℝ) := tendsto_const_nhds.eventually_lt hnorm' hN
  have hdir' : ∀ᶠ n in atTop, 3*(squaredNormQ (w n) : ℝ)/4 < ((exactDotBox (boxes n) (pointBoxes (w n))).lo : ℝ) :=
    ((hnorm'.const_mul 3).div_const 4).eventually_lt hdir (by linarith)
  have hupper' : ∀ᶠ n in atTop, ((exactDotBox (boxes n) (boxes n)).hi : ℝ) < 4*(squaredNormQ (w n) : ℝ) :=
    hupper.eventually_lt (hnorm'.const_mul 4) (by linarith)
  filter_upwards [hnpos,hdir',hupper'] with n hp hd hu
  refine ⟨move x (w n) (-eta),?_⟩
  have hc : exactRescueCheck L eta (boxes n) (w n) = true := by
    apply decide_eq_true
    exact ⟨hL,he,hs,by exact_mod_cast hp,by exact_mod_cast hd.le,by exact_mod_cast hu.le⟩
  simp [exactRescue,w,hc]

/-- A truly zero gradient eventually receives a stationarity certificate
for every strictly positive tolerance. Zero tolerance is deliberately
excluded: a convergent interval need not ever be a singleton. -/
theorem zero_stationary_eventually {d : Nat} (boxes : Nat → IVec d) (tol : ℚ)
    (ht : 0 < tol) (h : TighteningGradient boxes (0 : RVec d)) :
    ∀ᶠ n in atTop, stationary (boxes n) tol = true := by
  have ht' : 0 < (tol : ℝ) := by exact_mod_cast ht
  have hcoord (i : Fin d) : ∀ᶠ n in atTop, -(tol : ℝ) < ((boxes n i).lo : ℝ) ∧ ((boxes n i).hi : ℝ) < (tol : ℝ) := by
    have hl := tendsto_const_nhds.eventually_lt (h i).1 (show -(tol : ℝ) < (0 : RVec d) i by simp; linarith)
    have hu := (h i).2.eventually_lt tendsto_const_nhds (show (0 : RVec d) i < (tol : ℝ) by simpa using ht')
    filter_upwards [hl,hu] with n hl hu using And.intro hl hu
  have hall : ∀ᶠ n in atTop, ∀ i, -(tol : ℝ) < ((boxes n i).lo : ℝ) ∧ ((boxes n i).hi : ℝ) < (tol : ℝ) := Filter.eventually_all.mpr hcoord
  filter_upwards [hall] with n hn
  apply decide_eq_true
  refine ⟨ht.le,fun i => ?_⟩
  exact ⟨by exact_mod_cast (hn i).1.le,by exact_mod_cast (hn i).2.le⟩

/-- With an arbitrarily tightening gradient oracle, the safeguarded
iteration at a fixed state cannot remain unresolved forever. The other
oracles may still force the fast quasi-Newton branch to fail; the exact
rescue is sufficient. Positive tolerance and the smoothness step-size
conditions are essential. -/
theorem safeguarded_eventually_resolves {d : Nat} (c : SafeguardedConfig)
    (eval : Nat → QPoint d → RatInterval) (grad : Nat → QPoint d → IVec d) (s : LBFGSState d) (g : RVec d)
    (h : TighteningGradient (fun n => grad n s.position) g) (ht : 0 < c.tol)
    (hL : 0 ≤ c.smoothness) (he : 0 < c.rescueStep) (hs : c.smoothness*c.rescueStep ≤ 1) :
    ∀ᶠ n in atTop, safeguardedLBFGS {c with bits := n} (eval n) (grad n) s ≠ .unresolved := by
  by_cases hz : g = 0
  · subst g
    filter_upwards [zero_stationary_eventually (fun n => grad n s.position) c.tol ht h] with n hn
    simp [safeguardedLBFGS,lbfgsStep,hn]
  · filter_upwards [exact_rescue_eventually c.smoothness c.rescueStep (fun n => grad n s.position) g s.position h hz hL he hs] with n hn
    obtain ⟨out,hout⟩ := hn
    simp only [safeguardedLBFGS, hout]
    cases lbfgsStep n c.memory c.gamma c.tol c.armijo c.steps (eval n) (grad n) s with
    | stationary => simp
    | unresolved => simp
    | progress t => by_cases hh : relativeDecrease c.rate (grad n s.position) (eval n s.position) (eval n t.position) = true <;> simp [hh]

/-- A finite sufficiently long prefix of precision budgets contains a
successful attempt, when the oracle contract permits arbitrary refinement.
This does not prove a bound on the needed prefix length. -/
theorem safeguarded_finite_precision_prefix {d : Nat} (c : SafeguardedConfig)
    (eval : Nat → QPoint d → RatInterval) (grad : Nat → QPoint d → IVec d) (s : LBFGSState d) (g : RVec d)
    (h : TighteningGradient (fun n => grad n s.position) g) (ht : 0 < c.tol)
    (hL : 0 ≤ c.smoothness) (he : 0 < c.rescueStep) (hs : c.smoothness*c.rescueStep ≤ 1) :
    ∃ n, tryLBFGSPrecisions (fun p t => safeguardedLBFGS {c with bits := p} (eval p) (grad p) t) s (List.range (n+1)) ≠ .unresolved := by
  obtain ⟨n,hn⟩ := (safeguarded_eventually_resolves c eval grad s g h ht hL he hs).exists
  refine ⟨n,fun hu => hn ?_⟩
  exact (precision_unresolved_iff _ _ _).mp hu n (List.mem_range.mpr (Nat.lt_succ_self _))

end AxiomInfer.Optimization

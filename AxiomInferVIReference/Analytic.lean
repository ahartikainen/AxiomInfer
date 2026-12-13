import AxiomInferVIReference.Runner
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
namespace AxiomInfer.VIReference

/-- Objective for one fixed noise draw, up to constants independent of the
variational parameters. The exact executable runner computes the polynomial
term and the positive factor, rather than approximating logarithms silently. -/
noncomputable def sampleObjective (m : Target) (s : Params ℝ) (e : ℝ × ℝ) : ℝ :=
  logDensity m (affine s e) + Real.log s.a + Real.log s.c

noncomputable def batchObjective (m : Target) (s : Params ℝ) (es : List (ℝ × ℝ)) : ℝ :=
  (es.map (fun e => sampleObjective m s e)).sum / (es.length : ℝ)

theorem affine_addScaled (s d : Params ℝ) (e : ℝ × ℝ) (t : ℝ) :
    affine (addScaled s d t) e = ((affine s e).1+t*(affine d e).1,(affine s e).2+t*(affine d e).2) := by
  apply Prod.ext <;> simp only [affine,addScaled] <;> ring

theorem linear_derivative (x u : ℝ) : HasDerivAt (fun t : ℝ => x+t*u) u 0 := by
  simpa only [zero_add,id_eq,one_mul] using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const u)

theorem density_derivative (m : Target) (x y u v : ℝ) :
    HasDerivAt (fun t : ℝ => logDensity m (x+t*u,y+t*v))
      ((gradient m (x,y)).1*u+(gradient m (x,y)).2*v) 0 := by
  cases m with
  | correlatedGaussian =>
    have hx := linear_derivative (x-1) u
    have hy := linear_derivative (y+2) v
    have h := ((((hx.pow 2).const_mul 2).add ((hx.mul hy).const_mul 2)).add ((hy.pow 2).const_mul 3)).neg.div_const 2
    convert h using 1
    · funext t; simp [logDensity]; ring
    · simp [gradient]; ring
  | coupledQuartic =>
    have hx := linear_derivative x u
    have hy := linear_derivative y v
    have h := (((hx.pow 4).div_const 4).add ((hy.pow 2).div_const 2)).add ((hx.mul hy).div_const 2) |>.neg
    convert h using 1
    · rfl
    · simp [gradient]; ring

theorem sample_derivative (m : Target) (f : Family) (s d : Params ℝ) (e : ℝ × ℝ)
    (ha : 0 < s.a) (hc : 0 < s.c) (hd : f = .meanField → d.b = 0) :
    HasDerivAt (fun t => sampleObjective m (addScaled s d t) e)
      (dot (pathwise m f s e) d) 0 := by
  have h := density_derivative m (affine s e).1 (affine s e).2 (affine d e).1 (affine d e).2
  have hA : HasDerivAt (fun t : ℝ => Real.log (s.a+t*d.a)) (d.a/s.a) 0 := by
    simpa using (linear_derivative s.a d.a).log (by simpa using ha.ne')
  have hC : HasDerivAt (fun t : ℝ => Real.log (s.c+t*d.c)) (d.c/s.c) 0 := by
    simpa using (linear_derivative s.c d.c).log (by simpa using hc.ne')
  convert (h.fun_add hA).fun_add hC using 1
  · funext t; unfold sampleObjective; rw [affine_addScaled]; rfl
  · cases f with
    | meanField =>
      have hb := hd rfl
      simp [dot,pathwise,affine,hb]
      ring
    | fullRank => simp [dot,pathwise,affine]; ring

theorem sample_sum_derivative (m : Target) (f : Family) (s d : Params ℝ) (es : List (ℝ × ℝ))
    (ha : 0 < s.a) (hc : 0 < s.c) (hd : f = .meanField → d.b = 0) :
    HasDerivAt (fun t => (es.map (fun e => sampleObjective m (addScaled s d t) e)).sum)
      (es.map (fun e => dot (pathwise m f s e) d)).sum 0 := by
  induction es with
  | nil => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons e es ih =>
    simpa only [List.map_cons,List.sum_cons] using (sample_derivative m f s d e ha hc hd).fun_add ih

theorem batch_derivative (m : Target) (f : Family) (s d : Params ℝ) (es : List (ℝ × ℝ))
    (ha : 0 < s.a) (hc : 0 < s.c) (hd : f = .meanField → d.b = 0) :
    HasDerivAt (fun t => batchObjective m (addScaled s d t) es)
      (dot (batchGrad m f s es) d) 0 := by
  rw [batch_grad_dot]
  exact (sample_sum_derivative m f s d es ha hc hd).div_const _

/-- Finite batch entropy is independent of the base draw. -/
theorem sample_sum_objective (m : Target) (s : Params ℝ) (es : List (ℝ × ℝ)) :
    (es.map (fun e => sampleObjective m s e)).sum =
      (es.map (fun e => logDensity m (affine s e))).sum + (es.length : ℝ)*(Real.log s.a+Real.log s.c) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    rw [ih]
    change (logDensity m (affine s e) + Real.log s.a + Real.log s.c) + _ = _
    ring

theorem batch_objective_eq (m : Target) (s : Params ℝ) (es : List (ℝ × ℝ)) (h : es ≠ []) :
    batchObjective m s es = batchEnergy m s es + Real.log s.a + Real.log s.c := by
  unfold batchObjective batchEnergy
  rw [sample_sum_objective]
  have hn : (es.length : ℝ) ≠ 0 := by
    cases es with
    | nil => exact False.elim (h rfl)
    | cons e rest => exact ne_of_gt (by simp only [List.length_cons,Nat.cast_succ]; positivity)
  field_simp
  ring

/-- The expected correlated Gaussian energy follows from centered identity
noise moments. `signs` gives an exact four-point integration rule for the
quadratic objective, not an independent Gaussian random source. -/
noncomputable def gaussianObjective (s : Params ℝ) : ℝ :=
  gaussianEnergy s + Real.log s.a + Real.log s.c

theorem sign_objective (s : Params ℝ) : batchObjective .correlatedGaussian s signs = gaussianObjective s := by
  rw [batch_objective_eq _ _ _ (by simp [signs]),sign_energy]
  rfl

theorem gaussian_objective_derivative (f : Family) (s d : Params ℝ)
    (ha : 0 < s.a) (hc : 0 < s.c) (hd : f = .meanField → d.b = 0) :
    HasDerivAt (fun t => gaussianObjective (addScaled s d t)) (dot (gaussianGrad f s) d) 0 := by
  simpa only [sign_objective,sign_gradient] using batch_derivative .correlatedGaussian f s d signs ha hc hd

theorem scale_optimal_gap (k a a0 : ℝ) (ha : 0 < a) (ha0 : 0 < a0) (hstar : k*a0^2 = 1) :
    k/2*(a-a0)^2 ≤ (Real.log a0-k*a0^2/2)-(Real.log a-k*a^2/2) := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha ha0)
  rw [Real.log_div ha.ne' ha0.ne'] at h
  have he : a/a0 = k*a0*a := by
    apply (div_eq_iff ha0.ne').2
    calc
      a = (k*a0^2)*a := by rw [hstar,one_mul]
      _ = k*a0*a*a0 := by ring
  rw [he] at h
  nlinarith only [h,hstar]

noncomputable def fullOpt : Params ℝ := ⟨1,-2,Real.sqrt (3/5),-Real.sqrt (3/5)/3,Real.sqrt (1/3)⟩
noncomputable def meanOpt : Params ℝ := ⟨1,-2,Real.sqrt (1/2),0,Real.sqrt (1/3)⟩

theorem full_opt_positive : 0 < fullOpt.a ∧ 0 < fullOpt.c := by
  constructor <;> apply Real.sqrt_pos.2 <;> norm_num

theorem mean_opt_positive : 0 < meanOpt.a ∧ 0 < meanOpt.c := by
  constructor <;> apply Real.sqrt_pos.2 <;> norm_num

theorem mean_energy_nonneg (s : Params ℝ) : 0 ≤ meanEnergy s := by
  rw [gaussian_mean_square]; positivity

theorem full_opt_gap (s : Params ℝ) (ha : 0 < s.a) (hc : 0 < s.c) :
    meanEnergy s/2 + (5/6)*(s.a-fullOpt.a)^2 + (3/2)*(s.c-fullOpt.c)^2 +
      (3/2)*(s.b+s.a/3)^2 ≤ gaussianObjective fullOpt-gaussianObjective s := by
  have hsa : (5/3 : ℝ)*fullOpt.a^2 = 1 := by
    change (5/3 : ℝ)*(Real.sqrt (3/5))^2 = 1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/5)]; norm_num
  have hsc : (3 : ℝ)*fullOpt.c^2 = 1 := by
    change (3 : ℝ)*(Real.sqrt (1/3))^2 = 1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)]; norm_num
  have hA := scale_optimal_gap (5/3) s.a fullOpt.a ha full_opt_positive.1 hsa
  have hC := scale_optimal_gap 3 s.c fullOpt.c hc full_opt_positive.2 hsc
  have hm : meanEnergy fullOpt = 0 := by norm_num [meanEnergy,fullOpt]
  have hb : fullOpt.b+fullOpt.a/3 = 0 := by simp only [fullOpt]; ring
  unfold gaussianObjective gaussianEnergy
  rw [gaussian_factor_square fullOpt,gaussian_factor_square s,hm,hb]
  nlinarith only [hA,hC]

theorem mean_opt_gap (s : Params ℝ) (ha : 0 < s.a) (hc : 0 < s.c) (hb : s.b = 0) :
    meanEnergy s/2 + (s.a-meanOpt.a)^2 + (3/2)*(s.c-meanOpt.c)^2 ≤
      gaussianObjective meanOpt-gaussianObjective s := by
  have hsa : (2 : ℝ)*meanOpt.a^2 = 1 := by
    change (2 : ℝ)*(Real.sqrt (1/2))^2 = 1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]; norm_num
  have hsc : (3 : ℝ)*meanOpt.c^2 = 1 := by
    change (3 : ℝ)*(Real.sqrt (1/3))^2 = 1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)]; norm_num
  have hA := scale_optimal_gap 2 s.a meanOpt.a ha mean_opt_positive.1 hsa
  have hC := scale_optimal_gap 3 s.c meanOpt.c hc mean_opt_positive.2 hsc
  have hm : meanEnergy meanOpt = 0 := by norm_num [meanEnergy,meanOpt]
  have hb0 : meanOpt.b = 0 := rfl
  unfold gaussianObjective gaussianEnergy factorEnergy
  rw [hm,hb,hb0]
  nlinarith only [hA,hC]

theorem full_opt_maximizes (s : Params ℝ) (ha : 0 < s.a) (hc : 0 < s.c) :
    gaussianObjective s ≤ gaussianObjective fullOpt := by
  have h := full_opt_gap s ha hc
  have hm := mean_energy_nonneg s
  nlinarith only [h,hm,sq_nonneg (s.a-fullOpt.a),sq_nonneg (s.c-fullOpt.c),sq_nonneg (s.b+s.a/3)]

theorem mean_opt_maximizes (s : Params ℝ) (ha : 0 < s.a) (hc : 0 < s.c) (hb : s.b = 0) :
    gaussianObjective s ≤ gaussianObjective meanOpt := by
  have h := mean_opt_gap s ha hc hb
  have hm := mean_energy_nonneg s
  nlinarith only [h,hm,sq_nonneg (s.a-meanOpt.a),sq_nonneg (s.c-meanOpt.c)]

theorem full_opt_covariance : covariance fullOpt = ((3/5 : ℝ),(-1/5 : ℝ),(2/5 : ℝ)) := by
  have hA := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/5)
  have hC := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)
  simp only [covariance,fullOpt,Prod.mk.injEq]
  constructor
  · exact hA
  · constructor <;> nlinarith only [hA,hC]

theorem mean_opt_covariance : covariance meanOpt = ((1/2 : ℝ),0,(1/3 : ℝ)) := by
  norm_num [covariance,meanOpt]

theorem covariance_positive (s : Params ℝ) (ha : 0 < s.a) (hc : 0 < s.c) :
    0 < (covariance s).1 ∧ 0 < (covariance s).1*(covariance s).2.2-(covariance s).2.1^2 := by
  rw [covariance_determinant]
  change 0 < s.a^2 ∧ 0 < (s.a*s.c)^2
  constructor <;> positivity

theorem full_opt_energy : gaussianEnergy fullOpt = -1 := by
  have ha : fullOpt.a^2 = 3/5 := Real.sq_sqrt (by norm_num)
  have hc : fullOpt.c^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hb : fullOpt.b+fullOpt.a/3 = 0 := by simp only [fullOpt]; ring
  have hm : meanEnergy fullOpt = 0 := by norm_num [meanEnergy,fullOpt]
  rw [gaussianEnergy,gaussian_factor_square,hm,hb,ha,hc]
  norm_num

theorem mean_opt_energy : gaussianEnergy meanOpt = -1 := by
  have ha : meanOpt.a^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hc : meanOpt.c^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hb : meanOpt.b = 0 := rfl
  have hm : meanEnergy meanOpt = 0 := by norm_num [meanEnergy,meanOpt]
  rw [gaussianEnergy,factorEnergy,hm,hb,ha,hc]
  ring

theorem full_opt_det : (fullOpt.a*fullOpt.c)^2 = (1/5 : ℝ) := by
  rw [mul_pow]
  change (Real.sqrt (3/5))^2*(Real.sqrt (1/3))^2 = (1/5 : ℝ)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/5),Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)]
  norm_num

theorem mean_opt_det : (meanOpt.a*meanOpt.c)^2 = (1/6 : ℝ) := by
  rw [mul_pow]
  change (Real.sqrt (1/2))^2*(Real.sqrt (1/3))^2 = (1/6 : ℝ)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2),Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3)]
  norm_num

theorem entropy_log_det (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Real.log a+Real.log c = Real.log ((a*c)^2)/2 := by
  rw [Real.log_pow,Real.log_mul ha.ne' hc.ne']
  norm_num

noncomputable def optimum (f : Family) : Params ℝ := if f = .fullRank then fullOpt else meanOpt

theorem optimum_positive (f : Family) : 0 < (optimum f).a ∧ 0 < (optimum f).c := by
  cases f
  · exact mean_opt_positive
  · exact full_opt_positive

theorem optimum_energy (f : Family) : gaussianEnergy (optimum f) = -1 := by
  cases f
  · exact mean_opt_energy
  · exact full_opt_energy

theorem optimum_det (f : Family) : ((optimum f).a*(optimum f).c)^2 = optimumDetSq f := by
  cases f
  · exact mean_opt_det
  · exact full_opt_det

theorem gaussian_gap_upper (f : Family) (s : Params ℝ) (ha : 0 < s.a) (hc : 0 < s.c) :
    gaussianObjective (optimum f)-gaussianObjective s ≤ gaussianGapUpper f s := by
  have hp := optimum_positive f
  have h0 : 0 < ((optimum f).a*(optimum f).c)^2 := pow_pos (mul_pos hp.1 hp.2) 2
  have hs : 0 < (s.a*s.c)^2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos h0 hs)
  rw [Real.log_div h0.ne' hs.ne',optimum_det] at hlog
  have hE := entropy_log_det (optimum f).a (optimum f).c hp.1 hp.2
  rw [optimum_det] at hE
  have hS := entropy_log_det s.a s.c ha hc
  unfold gaussianObjective gaussianGapUpper
  rw [optimum_energy]
  linarith only [hE,hS,hlog]

/-- The executable rational formulas embed into the real objective's
parameters without changing the model, tape or coordinate order. -/
def toReal (s : Params ℚ) : Params ℝ := ⟨s.x,s.y,s.a,s.b,s.c⟩
def realNoise (e : ℚ × ℚ) : ℝ × ℝ := (e.1,e.2)

theorem cast_addScaled (s g : Params ℚ) (eta : ℚ) :
    toReal (addScaled s g eta) = addScaled (toReal s) (toReal g) (eta : ℝ) := by
  simp [toReal,addScaled]

theorem cast_scale (s : Params ℚ) (eta : ℚ) :
    toReal (scale s eta) = scale (toReal s) (eta : ℝ) := by
  simp [toReal,scale]

theorem cast_pathwise (m : Target) (f : Family) (s : Params ℚ) (e : ℚ × ℚ) :
    toReal (pathwise m f s e) = pathwise m f (toReal s) (realNoise e) := by
  cases m <;> cases f <;> simp [toReal,pathwise,gradient,affine,realNoise]

theorem cast_total_grad (m : Target) (f : Family) (s : Params ℚ) (es : List (ℚ × ℚ)) :
    toReal (totalGrad m f s es) = totalGrad m f (toReal s) (es.map realNoise) := by
  induction es with
  | nil => simp [totalGrad,zeroParams,toReal]
  | cons e es ih => simp [totalGrad,cast_addScaled,cast_pathwise,ih]

theorem cast_batch_grad (m : Target) (f : Family) (s : Params ℚ) (es : List (ℚ × ℚ)) :
    toReal (batchGrad m f s es) = batchGrad m f (toReal s) (es.map realNoise) := by
  simp [batchGrad,cast_scale,cast_total_grad]

theorem cast_gap_upper (f : Family) (s : Params ℚ) :
    ((gaussianGapUpper f s : ℚ) : ℝ) = gaussianGapUpper f (toReal s) := by
  cases f <;> simp [gaussianGapUpper,gaussianEnergy,meanEnergy,factorEnergy,optimumDetSq,toReal]

theorem rational_batch_derivative (m : Target) (f : Family) (s : Params ℚ) (d : Params ℝ)
    (es : List (ℚ × ℚ)) (h : valid f s) (hd : f = .meanField → d.b = 0) :
    HasDerivAt (fun t => batchObjective m (addScaled (toReal s) d t) (es.map realNoise))
      (dot (toReal (batchGrad m f s es)) d) 0 := by
  rw [cast_batch_grad]
  exact batch_derivative m f (toReal s) d (es.map realNoise)
    (by change 0 < (s.a : ℝ); exact_mod_cast h.1) (by change 0 < (s.c : ℝ); exact_mod_cast h.2.1) hd

theorem rational_gap_certificate (f : Family) (s : Params ℚ) (h : valid f s) (tol : ℚ)
    (hb : gaussianGapUpper f s ≤ tol) :
    gaussianObjective (optimum f)-gaussianObjective (toReal s) ≤ (tol : ℝ) := by
  have h' := gaussian_gap_upper f (toReal s) (by change 0 < (s.a : ℝ); exact_mod_cast h.1) (by change 0 < (s.c : ℝ); exact_mod_cast h.2.1)
  rw [← cast_gap_upper] at h'
  exact h'.trans (by exact_mod_cast hb)

end AxiomInfer.VIReference

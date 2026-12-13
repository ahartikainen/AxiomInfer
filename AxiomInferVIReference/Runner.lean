import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace AxiomInfer.VIReference

/-- The diagonal entries are positive scales, NOT log scales. -/
structure Params (K : Type) where
  x : K
  y : K
  a : K
  b : K
  c : K
  deriving DecidableEq, Repr

inductive Family where
  | meanField | fullRank
  deriving DecidableEq, Repr

inductive Target where
  | correlatedGaussian | coupledQuartic
  deriving DecidableEq, Repr

variable {K : Type} [Field K]

def addScaled (s g : Params K) (eta : K) : Params K :=
  ⟨s.x+eta*g.x,s.y+eta*g.y,s.a+eta*g.a,s.b+eta*g.b,s.c+eta*g.c⟩

def dot (s t : Params K) : K :=
  s.x*t.x+s.y*t.y+s.a*t.a+s.b*t.b+s.c*t.c

def zeroParams : Params K := ⟨0,0,0,0,0⟩

def scale (s : Params K) (r : K) : Params K :=
  ⟨r*s.x,r*s.y,r*s.a,r*s.b,r*s.c⟩

def affine (s : Params K) (e : K × K) : K × K :=
  (s.x+s.a*e.1,s.y+s.b*e.1+s.c*e.2)

def logDensity (m : Target) (p : K × K) : K :=
  match m with
  | .correlatedGaussian => -(2*(p.1-1)^2+2*(p.1-1)*(p.2+2)+3*(p.2+2)^2)/2
  | .coupledQuartic => -(p.1^4/4+p.2^2/2+p.1*p.2/2)

def gradient (m : Target) (p : K × K) : K × K :=
  match m with
  | .correlatedGaussian => (-2*(p.1-1)-(p.2+2),-(p.1-1)-3*(p.2+2))
  | .coupledQuartic => (-p.1^3-p.2/2,-p.2-p.1/2)

/-- Gradient of log density at a fixed noise draw plus log(a)+log(c).
For mean field the lower coordinate is masked, rather than optimized. -/
def pathwise (m : Target) (f : Family) (s : Params K) (e : K × K) : Params K :=
  let g := gradient m (affine s e)
  ⟨g.1,g.2,g.1*e.1+1/s.a,if f = .fullRank then g.2*e.1 else 0,g.2*e.2+1/s.c⟩

/-- Coordinate conversion of the diagonal derivative only; this does NOT
identify the two algorithms' finite gradient steps. -/
def logDiagonalGradient (g s : Params K) : Params K :=
  ⟨g.x,g.y,s.a*g.a,g.b,s.c*g.c⟩

theorem log_diagonal_a (m : Target) (f : Family) (s : Params K) (e : K × K)
    (ha : s.a ≠ 0) :
    (logDiagonalGradient (pathwise m f s e) s).a = (gradient m (affine s e)).1*s.a*e.1+1 := by
  simp only [logDiagonalGradient,pathwise]
  field_simp

theorem log_diagonal_c (m : Target) (f : Family) (s : Params K) (e : K × K)
    (hc : s.c ≠ 0) :
    (logDiagonalGradient (pathwise m f s e) s).c = (gradient m (affine s e)).2*s.c*e.2+1 := by
  simp only [logDiagonalGradient,pathwise]
  field_simp

theorem pathwise_mean_field_lower (m : Target) (s : Params K) (e : K × K) :
    (pathwise m .meanField s e).b = 0 := by simp [pathwise]

def totalGrad (m : Target) (f : Family) (s : Params K) (noise : List (K × K)) : Params K :=
  match noise with
  | [] => zeroParams
  | e::rest => addScaled (totalGrad m f s rest) (pathwise m f s e) 1

def batchGrad (m : Target) (f : Family) (s : Params K) (noise : List (K × K)) : Params K :=
  scale (totalGrad m f s noise) (1/(noise.length : K))

def batchEnergy (m : Target) (s : Params K) (noise : List (K × K)) : K :=
  (noise.map (fun e => logDensity m (affine s e))).sum/(noise.length : K)

theorem total_grad_mean_field_lower (m : Target) (s : Params K) (es : List (K × K)) :
    (totalGrad m .meanField s es).b = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [totalGrad,addScaled,ih,pathwise_mean_field_lower]

theorem batch_grad_mean_field_lower (m : Target) (s : Params K) (es : List (K × K)) :
    (batchGrad m .meanField s es).b = 0 := by simp [batchGrad,scale,total_grad_mean_field_lower]

theorem dot_addScaled (s g d : Params K) (r : K) :
    dot (addScaled s g r) d = dot s d + r*dot g d := by
  simp only [dot,addScaled]; ring

theorem dot_scale (s d : Params K) (r : K) : dot (scale s r) d = r*dot s d := by
  simp only [dot,scale]; ring

theorem total_grad_dot (m : Target) (f : Family) (s d : Params K) (es : List (K × K)) :
    dot (totalGrad m f s es) d = (es.map (fun e => dot (pathwise m f s e) d)).sum := by
  induction es with
  | nil => simp [totalGrad,dot,zeroParams]
  | cons e es ih => simp [totalGrad,dot_addScaled,ih,add_comm]

theorem batch_grad_dot (m : Target) (f : Family) (s d : Params K) (es : List (K × K)) :
    dot (batchGrad m f s es) d = (es.map (fun e => dot (pathwise m f s e) d)).sum/(es.length : K) := by
  rw [batchGrad,dot_scale,total_grad_dot]; ring

/-- The Gaussian expected log density (up to its normalization constant).
This expression is also the exact batch energy whenever the noise moments
are centered with identity second moment. -/
def meanEnergy (s : Params K) : K :=
  2*(s.x-1)^2+2*(s.x-1)*(s.y+2)+3*(s.y+2)^2

def factorEnergy (s : Params K) : K :=
  2*s.a^2+2*s.a*s.b+3*(s.b^2+s.c^2)

def gaussianEnergy (s : Params K) : K := -(meanEnergy s+factorEnergy s)/2

def gaussianGrad (f : Family) (s : Params K) : Params K :=
  ⟨-2*(s.x-1)-(s.y+2),-(s.x-1)-3*(s.y+2),-2*s.a-s.b+1/s.a,
    if f = .fullRank then -s.a-3*s.b else 0,-3*s.c+1/s.c⟩

def signs : List (K × K) := [(-1,-1),(-1,1),(1,-1),(1,1)]

theorem sign_energy [CharZero K] (s : Params K) : batchEnergy .correlatedGaussian s signs = gaussianEnergy s := by
  simp [batchEnergy,signs,logDensity,affine,gaussianEnergy,meanEnergy,factorEnergy]
  ring

theorem sign_gradient [CharZero K] (f : Family) (s : Params K) : batchGrad .correlatedGaussian f s signs = gaussianGrad f s := by
  cases f <;> simp [batchGrad,totalGrad,signs,scale,addScaled,zeroParams,pathwise,gradient,affine,gaussianGrad] <;> (repeat' constructor) <;> ring

/-- Covariance entries (C11,C12,C22). No approximate matrix inverse. -/
def covariance (s : Params K) : K × K × K := (s.a^2,s.a*s.b,s.b^2+s.c^2)

theorem covariance_determinant (s : Params K) :
    (covariance s).1*(covariance s).2.2-(covariance s).2.1^2 = (s.a*s.c)^2 := by
  simp only [covariance]; ring

theorem gaussian_mean_square [CharZero K] (s : Params K) :
    meanEnergy s = (5/3)*(s.x-1)^2+3*(s.y+2+(s.x-1)/3)^2 := by
  unfold meanEnergy; ring

theorem gaussian_factor_square [CharZero K] (s : Params K) :
    factorEnergy s = (5/3)*s.a^2+3*(s.b+s.a/3)^2+3*s.c^2 := by
  unfold factorEnergy; ring

/-- Upper bound on the Gaussian objective gap using log r ≤ r-1.
Valid only for positive scales and the admitted family. -/
def optimumDetSq (f : Family) : K := if f = .fullRank then 1/5 else 1/6

def gaussianGapUpper (f : Family) (s : Params K) : K :=
  -1-gaussianEnergy s+(optimumDetSq f/(s.a*s.c)^2-1)/2

-- All executable numerical and replay contracts below use exact rationals.
def valid (f : Family) (s : Params ℚ) : Prop := 0 < s.a ∧ 0 < s.c ∧ (f = .meanField → s.b = 0)
instance (f : Family) (s : Params ℚ) : Decidable (valid f s) := by unfold valid; infer_instance

def near (tol : ℚ) (s g : Params ℚ) : Prop :=
  |s.x-g.x| ≤ tol ∧ |s.y-g.y| ≤ tol ∧ |s.a-g.a| ≤ tol ∧ |s.b-g.b| ≤ tol ∧ |s.c-g.c| ≤ tol
instance (tol : ℚ) (s g : Params ℚ) : Decidable (near tol s g) := by unfold near; infer_instance

/-- Deterministic dyadic proposal. The error is checked, not assumed from
an implementation of integer division. -/
def roundDown (bits : Nat) (q : ℚ) : ℚ :=
  let d : Int := 2^bits
  ((q.num*d/(q.den : Int) : Int) : ℚ)/(d : ℚ)

def rounded (bits : Nat) (s : Params ℚ) : Params ℚ :=
  ⟨roundDown bits s.x,roundDown bits s.y,roundDown bits s.a,roundDown bits s.b,roundDown bits s.c⟩

theorem round_zero (p : Nat) : roundDown p 0 = 0 := by simp [roundDown]

/-- Euclidean division with a positive denominator yields a true floor,
including negative gradients. The bound is proved for every rational. -/
theorem round_down_error (p : Nat) (q : ℚ) :
    0 ≤ q-roundDown p q ∧ q-roundDown p q < 1/(2:ℚ)^p := by
  let n : ℤ := q.num*2^p
  let d : ℤ := q.den
  have hd : 0 < d := by change 0 < (q.den : ℤ); exact_mod_cast q.den_pos
  have hD : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hp : 0 < (2:ℚ)^p := by positivity
  have hQ : q*(q.den : ℚ) = q.num := by
    calc
      q*(q.den : ℚ) = (q.num/(q.den : ℚ))*(q.den : ℚ) := by rw [Rat.num_div_den]
      _ = _ := by field_simp
  have hdiv := congrArg (fun z : ℤ => (z : ℚ)) (Int.ediv_mul_add_emod n d)
  push_cast at hdiv
  have hn : (n : ℚ) = (q.num : ℚ)*(2:ℚ)^p := by simp [n]
  have hdd : (d : ℚ) = (q.den : ℚ) := by simp [d]
  rw [hn,hdd] at hdiv
  have he : q*(2:ℚ)^p - ((n/d : ℤ) : ℚ) = ((n%d : ℤ) : ℚ)/(q.den : ℚ) := by
    apply (eq_div_iff hD.ne').2
    have hmul := congrArg (fun t : ℚ => t*(2:ℚ)^p) hQ
    nlinarith only [hdiv,hmul]
  have hr : roundDown p q = ((n/d : ℤ) : ℚ)/(2:ℚ)^p := by
    simp [roundDown,n,d]
  have he' : q-roundDown p q = ((n%d : ℤ) : ℚ)/(q.den : ℚ)/(2:ℚ)^p := by
    rw [hr,← he]
    field_simp
  rw [he']
  have hm0 : 0 ≤ ((n%d : ℤ) : ℚ) := by exact_mod_cast Int.emod_nonneg n hd.ne'
  have hm1 : ((n%d : ℤ) : ℚ) < (q.den : ℚ) := by
    rw [← hdd]
    exact_mod_cast Int.emod_lt_of_pos n hd
  exact ⟨div_nonneg (div_nonneg hm0 hD.le) hp.le,
    div_lt_div_of_pos_right ((div_lt_iff₀ hD).2 (by simpa using hm1)) hp⟩

theorem rounded_near (p : Nat) (g : Params ℚ) (tol : ℚ) (h : 1/(2:ℚ)^p ≤ tol) :
    near tol (rounded p g) g := by
  have hq (q : ℚ) : |roundDown p q-q| ≤ tol := by
    have hb := round_down_error p q
    rw [abs_sub_comm,abs_of_nonneg hb.1]
    exact hb.2.le.trans h
  exact ⟨hq g.x,hq g.y,hq g.a,hq g.b,hq g.c⟩

theorem rounded_lower_zero (p : Nat) (s : Params ℚ) (h : s.b = 0) : (rounded p s).b = 0 := by
  simp [rounded,h,round_zero]

/-- The input gradient is computed once from the original tape. Search
selects the first admitted rounded gradient; it never redraws noise. -/
def certify (g : Params ℚ) (tol : ℚ) : List Nat → Option (Nat × Params ℚ)
  | [] => none
  | p::ps => if p ≤ 256 ∧ near tol (rounded p g) g then some (p,rounded p g) else certify g tol ps

theorem certify_sound (g : Params ℚ) (tol : ℚ) (ps : List Nat) (p : Nat) (out : Params ℚ)
    (h : certify g tol ps = some (p,out)) : p ∈ ps ∧ p ≤ 256 ∧ out = rounded p g ∧ near tol out g := by
  induction ps with
  | nil => simp [certify] at h
  | cons k ks ih =>
    by_cases hk : k ≤ 256 ∧ near tol (rounded k g) g
    · simp [certify,hk] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨by simp,hk.1,rfl,hk.2⟩
    · have hh := ih (by simpa [certify,hk] using h)
      exact ⟨List.mem_cons_of_mem k hh.1,hh.2⟩

theorem certify_append (g : Params ℚ) (tol : ℚ) (ps qs : List Nat) :
    certify g tol (ps++qs) = (certify g tol ps).orElse (fun _ => certify g tol qs) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => by_cases hp : p ≤ 256 ∧ near tol (rounded p g) g <;> simp [certify,hp,ih]

theorem certify_none_iff (g : Params ℚ) (tol : ℚ) (ps : List Nat) :
    certify g tol ps = none ↔ ∀ p ∈ ps, ¬ (p ≤ 256 ∧ near tol (rounded p g) g) := by
  induction ps with
  | nil => simp [certify]
  | cons p ps ih =>
    by_cases hp : p ≤ 256 ∧ near tol (rounded p g) g
    · simp [certify,hp]
    · simp only [certify,hp,ite_false,ih]
      constructor
      · intro h k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hp
        · exact h k hk
      · intro h k hk
        exact h k (List.mem_cons_of_mem p hk)

theorem certify_exists (g : Params ℚ) (tol : ℚ) (ps : List Nat) (p : Nat)
    (hp : p ∈ ps) (hb : p ≤ 256) (ht : 1/(2:ℚ)^p ≤ tol) :
    ∃ r, certify g tol ps = some r := by
  cases h : certify g tol ps with
  | none => exact False.elim ((certify_none_iff g tol ps).1 h p hp ⟨hb,rounded_near p g tol ht⟩)
  | some r => exact ⟨r,rfl⟩

theorem scalar_update_error (s a b eta tol : ℚ) (heta : 0 ≤ eta) (h : |a-b| ≤ tol) :
    |(s+eta*a)-(s+eta*b)| ≤ eta*tol := by
  rw [show (s+eta*a)-(s+eta*b) = eta*(a-b) by ring,abs_mul,abs_of_nonneg heta]
  exact mul_le_mul_of_nonneg_left h heta

theorem update_error (s a b : Params ℚ) (eta tol : ℚ) (heta : 0 ≤ eta) (h : near tol a b) :
    near (eta*tol) (addScaled s a eta) (addScaled s b eta) := by
  rcases h with ⟨hx,hy,ha,hb,hc⟩
  exact ⟨scalar_update_error _ _ _ _ _ heta hx,scalar_update_error _ _ _ _ _ heta hy,
    scalar_update_error _ _ _ _ _ heta ha,scalar_update_error _ _ _ _ _ heta hb,
    scalar_update_error _ _ _ _ _ heta hc⟩

structure State where
  params : Params ℚ
  cursor : Nat
  deriving DecidableEq, Repr

structure Job where
  address : Nat
  eta : ℚ
  noise : List (ℚ × ℚ)
  tolerance : ℚ
  precisions : List Nat
  deriving DecidableEq, Repr

inductive Failure where
  | invalid | unresolved | outside
  deriving DecidableEq, Repr

structure Accepted where
  state : State
  bits : Nat
  deriving DecidableEq, Repr

def admitted (f : Family) (s : State) (j : Job) : Prop :=
  valid f s.params ∧ j.address = s.cursor ∧ 0 < j.eta ∧ 0 ≤ j.tolerance ∧ j.noise ≠ []
instance (f : Family) (s : State) (j : Job) : Decidable (admitted f s j) := by unfold admitted; infer_instance

/-- A successful step advances the cursor exactly once. Outside the positive
scale domain is a failed optimization step, not a resampled draw. -/
def step (m : Target) (f : Family) (s : State) (j : Job) : Except Failure Accepted :=
  if admitted f s j then
    match certify (batchGrad m f s.params j.noise) j.tolerance j.precisions with
    | none => .error .unresolved
    | some (p,g) =>
      let out := addScaled s.params g j.eta
      if valid f out then .ok ⟨⟨out,s.cursor+1⟩,p⟩ else .error .outside
  else .error .invalid

theorem step_invalid (m : Target) (f : Family) (s : State) (j : Job) (h : ¬ admitted f s j) :
    step m f s j = .error .invalid := by simp [step,h]

theorem step_unresolved (m : Target) (f : Family) (s : State) (j : Job) (h : admitted f s j)
    (hn : certify (batchGrad m f s.params j.noise) j.tolerance j.precisions = none) :
    step m f s j = .error .unresolved := by simp [step,h,hn]

theorem step_sound (m : Target) (f : Family) (s : State) (j : Job) (out : Accepted)
    (h : step m f s j = .ok out) :
    admitted f s j ∧ valid f out.state.params ∧ out.state.cursor = s.cursor+1 ∧
    out.bits ∈ j.precisions ∧ out.bits ≤ 256 ∧
    near (j.eta*j.tolerance) out.state.params (addScaled s.params (batchGrad m f s.params j.noise) j.eta) := by
  by_cases hv : admitted f s j
  · cases hg : certify (batchGrad m f s.params j.noise) j.tolerance j.precisions with
    | none => simp [step,hv,hg] at h
    | some v =>
      obtain ⟨p,g⟩ := v
      by_cases ho : valid f (addScaled s.params g j.eta)
      · simp [step,hv,hg,ho] at h
        subst out
        have hs := certify_sound _ _ _ _ _ hg
        exact ⟨hv,ho,rfl,hs.1,hs.2.1,update_error _ _ _ _ _ hv.2.2.1.le hs.2.2.2⟩
      · simp [step,hv,hg,ho] at h
  · simp [step,hv] at h

/-- Atomic failure: no partially updated state is returned. A caller may
retry the same addressed job or resume from a prior successful prefix. -/
def run (m : Target) (f : Family) : State → List Job → Except Failure State
  | s, [] => if valid f s.params then .ok s else .error .invalid
  | s, j::js => (step m f s j).bind (fun a => run m f a.state js)

theorem run_sound (m : Target) (f : Family) (s out : State) (js : List Job)
    (h : run m f s js = .ok out) : valid f s.params ∧ valid f out.params ∧ out.cursor = s.cursor+js.length := by
  induction js generalizing s with
  | nil =>
    by_cases hv : valid f s.params
    · simp [run,hv] at h; subst out; simp [hv]
    · simp [run,hv] at h
  | cons j js ih =>
    cases hs : step m f s j with
    | error e => simp [run,hs,Except.bind] at h
    | ok a =>
      have hr : run m f a.state js = .ok out := by simpa [run,hs,Except.bind] using h
      have ht := ih a.state hr
      have hk := step_sound m f s j a hs
      refine ⟨hk.1.1,ht.2.1,?_⟩
      rw [ht.2.2,hk.2.2.1]; simp [Nat.add_comm,Nat.add_left_comm]

theorem run_invalid_initial (m : Target) (f : Family) (s : State) (js : List Job)
    (h : ¬ valid f s.params) : run m f s js = .error .invalid := by
  cases js with
  | nil => simp [run,h]
  | cons j js => simp [run,step,admitted,h,Except.bind]

theorem run_append (m : Target) (f : Family) (s : State) (xs ys : List Job) :
    run m f s (xs++ys) = (run m f s xs).bind (fun t => run m f t ys) := by
  induction xs generalizing s with
  | nil =>
    by_cases h : valid f s.params
    · simp [run,h,Except.bind]
    · simp [run,h,Except.bind,run_invalid_initial m f s ys h]
  | cons j js ih =>
    cases h : step m f s j with
    | error e => simp [run,h,Except.bind]
    | ok a => simp [run,h,Except.bind,ih]

theorem run_failed_prefix (m : Target) (f : Family) (s : State) (xs ys : List Job) (e : Failure)
    (h : run m f s xs = .error e) : run m f s (xs++ys) = .error e := by
  simp [run_append,h,Except.bind]

theorem run_resume (m : Target) (f : Family) (s t : State) (xs ys : List Job)
    (h : run m f s xs = .ok t) : run m f s (xs++ys) = run m f t ys := by
  simp [run_append,h,Except.bind]

end AxiomInfer.VIReference

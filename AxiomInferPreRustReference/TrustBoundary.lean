import AxiomInferPreRustReference.Execution

set_option autoImplicit false
namespace AxiomInfer.PreRustReference

/-- Along a CG search ray, a rational bracket keeps one feasible endpoint
and one strictly outside the squared trust radius. No square-root rounding
is trusted. -/
def rayRadius (o x d : V) (t : ℚ) : ℚ := normSq (sub (add x (scale t d)) o)

structure BoundaryBracket where
  inside : ℚ
  outside : ℚ
  deriving DecidableEq, Repr

def BoundaryBracket.Valid (o x d : V) (r : ℚ) (b : BoundaryBracket) : Prop :=
  0 ≤ b.inside ∧ b.inside ≤ b.outside ∧ rayRadius o x d b.inside ≤ r ∧ r < rayRadius o x d b.outside

def bisectBoundary (o x d : V) (r : ℚ) (b : BoundaryBracket) : BoundaryBracket :=
  let mid := (b.inside+b.outside)/2
  if rayRadius o x d mid ≤ r then ⟨mid,b.outside⟩ else ⟨b.inside,mid⟩

theorem bisect_boundary_valid (o x d : V) (r : ℚ) (b : BoundaryBracket)
    (h : b.Valid o x d r) : (bisectBoundary o x d r b).Valid o x d r := by
  rcases h with ⟨h0,h1,h2,h3⟩
  simp only [bisectBoundary,BoundaryBracket.Valid]
  split
  · rename_i hm
    exact ⟨by linarith,by linarith,hm,h3⟩
  · rename_i hm
    exact ⟨h0,by linarith,h2,lt_of_not_ge hm⟩

theorem bisect_boundary_width (o x d : V) (r : ℚ) (b : BoundaryBracket) :
    (bisectBoundary o x d r b).outside-(bisectBoundary o x d r b).inside = (b.outside-b.inside)/2 := by
  simp only [bisectBoundary]
  split <;> ring

def boundaryRun (o x d : V) (r : ℚ) (b : BoundaryBracket) : Nat → BoundaryBracket
  | 0 => b
  | n+1 => boundaryRun o x d r (bisectBoundary o x d r b) n

theorem boundary_run_valid (o x d : V) (r : ℚ) (b : BoundaryBracket) (n : Nat)
    (h : b.Valid o x d r) : (boundaryRun o x d r b n).Valid o x d r := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih => exact ih _ (bisect_boundary_valid o x d r b h)

theorem boundary_run_width (o x d : V) (r : ℚ) (b : BoundaryBracket) (n : Nat) :
    (boundaryRun o x d r b n).outside-(boundaryRun o x d r b n).inside = (b.outside-b.inside)/2^n := by
  induction n generalizing b with
  | zero => simp [boundaryRun]
  | succ n ih =>
    rw [boundaryRun,ih,bisect_boundary_width,pow_succ]
    ring

structure BoundaryMove where
  x : V
  bracket : BoundaryBracket
  negativeCurvature : Bool
  deriving DecidableEq, Repr

/-- Admit a conservative feasible endpoint only with a positive ray step,
a narrow sign bracket, and actual objective decrease. Budget exhaustion or
an invalid upper bracket is unresolved rather than a successful move. -/
def trustBoundary (m : Quad) (o x d : V) (r upper tolerance : ℚ) (budget : Nat) : Option BoundaryMove :=
  if !(decide (0 ≤ r ∧ 0 < upper ∧ 0 < tolerance ∧ rayRadius o x d 0 ≤ r ∧ r < rayRadius o x d upper ∧ dot (m.grad x) d < 0)) then none else
  let b := boundaryRun o x d r ⟨0,upper⟩ budget
  let y := add x (scale b.inside d)
  if 0 < b.inside ∧ b.outside-b.inside ≤ tolerance ∧ m.value y < m.value x then
    some ⟨y,b,decide (dot d (m.hvp d) ≤ 0)⟩ else none

theorem trust_boundary_sound (m : Quad) (o x d : V) (r u tol : ℚ) (n : Nat) (out : BoundaryMove)
    (h : trustBoundary m o x d r u tol n = some out) :
    out.bracket.Valid o x d r ∧ 0 < out.bracket.inside ∧ out.bracket.outside-out.bracket.inside ≤ tol ∧
    out.x = add x (scale out.bracket.inside d) ∧ normSq (sub out.x o) ≤ r ∧ m.value out.x < m.value x ∧
    out.negativeCurvature = decide (dot d (m.hvp d) ≤ 0) := by
  simp only [trustBoundary] at h
  split at h
  · contradiction
  · rename_i hg
    have hv : 0 ≤ r ∧ 0 < u ∧ 0 < tol ∧ rayRadius o x d 0 ≤ r ∧ r < rayRadius o x d u ∧ dot (m.grad x) d < 0 := by
      simpa using hg
    have hb := boundary_run_valid o x d r ⟨0,u⟩ n ⟨le_rfl,le_of_lt hv.2.1,hv.2.2.2.1,hv.2.2.2.2.1⟩
    split at h
    · rename_i ht
      cases h
      exact ⟨hb,ht.1,ht.2.1,rfl,hb.2.2.1,ht.2.2,rfl⟩
    · contradiction

theorem trust_boundary_budget (m : Quad) (o x d : V) (r u tol : ℚ) (n : Nat) (out : BoundaryMove)
    (h : trustBoundary m o x d r u tol n = some out) : u/2^n ≤ tol := by
  simp only [trustBoundary] at h
  split at h
  · contradiction
  · split at h
    · rename_i ht
      have hw := boundary_run_width o x d r ⟨0,u⟩ n
      simp only [sub_zero] at hw
      rw [← hw]
      exact ht.2.1
    · contradiction

/-- Integrate the fallback with the actual CG ray. Interior steps use the
existing implementation; a crossing or nonpositive curvature can terminate
at a certified feasible boundary point. Failed checks never mutate state. -/
inductive TrustMove where
  | interior (next : CGState)
  | boundary (next : BoundaryMove)
  deriving DecidableEq, Repr

def TrustMove.position : TrustMove → V
  | .interior s => s.x
  | .boundary s => s.x

def trustCGStep (m : Quad) (o : V) (r u tol : ℚ) (n : Nat) (s : CGState) : Option TrustMove :=
  if s.residual ≠ scale (-1) (m.grad s.x) ∨ s.residual = (0,0) ∨ r < normSq (sub s.x o) then none else
  match cgStep m o r s with
  | .ok t => if m.value t.x < m.value s.x then some (.interior t) else none
  | .error .nonPositiveCurvature | .error .unresolved => (trustBoundary m o s.x s.direction r u tol n).map TrustMove.boundary
  | .error _ => none

theorem trust_cg_step_sound (m : Quad) (o : V) (r u tol : ℚ) (n : Nat) (s : CGState) (out : TrustMove)
    (h : trustCGStep m o r u tol n s = some out) : normSq (sub out.position o) ≤ r ∧ m.value out.position < m.value s.x := by
  simp only [trustCGStep] at h
  split at h
  · contradiction
  · cases hg : cgStep m o r s with
    | ok t =>
      simp only [hg] at h
      split at h
      · cases h; exact ⟨cg_step_radius m o r s t hg,by assumption⟩
      · contradiction
    | error e =>
      cases e <;> simp only [hg] at h
      · contradiction
      · contradiction
      · cases hb : trustBoundary m o s.x s.direction r u tol n with
        | none => simp [hb] at h
        | some b =>
          simp [hb] at h; subst out
          have hs := trust_boundary_sound m o s.x s.direction r u tol n b hb
          exact ⟨hs.2.2.2.2.1,hs.2.2.2.2.2.1⟩
      · contradiction
      · cases hb : trustBoundary m o s.x s.direction r u tol n with
        | none => simp [hb] at h
        | some b =>
          simp [hb] at h; subst out
          have hs := trust_boundary_sound m o s.x s.direction r u tol n b hb
          exact ⟨hs.2.2.2.2.1,hs.2.2.2.2.2.1⟩

end AxiomInfer.PreRustReference

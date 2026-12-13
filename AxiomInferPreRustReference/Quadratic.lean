import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace AxiomInfer.PreRustReference

abbrev V := ℚ × ℚ

def add (u v : V) : V := (u.1+v.1,u.2+v.2)
def sub (u v : V) : V := (u.1-v.1,u.2-v.2)
def scale (t : ℚ) (u : V) : V := (t*u.1,t*u.2)
def dot (u v : V) : ℚ := u.1*v.1+u.2*v.2
def normSq (u : V) : ℚ := dot u u

theorem normSq_nonnegative (u : V) : 0 ≤ normSq u := by
  unfold normSq dot
  nlinarith [sq_nonneg u.1,sq_nonneg u.2]

theorem normSq_zero (u : V) : normSq u = 0 ↔ u = (0,0) := by
  rcases u with ⟨x,y⟩
  simp only [normSq,dot,Prod.mk.injEq]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  · rintro ⟨rfl,rfl⟩; norm_num

structure Sym2 where
  a : ℚ
  b : ℚ
  c : ℚ
  deriving DecidableEq, Repr

def Sym2.mul (m : Sym2) (u : V) : V := (m.a*u.1+m.b*u.2,m.b*u.1+m.c*u.2)
def Sym2.det (m : Sym2) : ℚ := m.a*m.c-m.b^2
def Sym2.spd (m : Sym2) : Bool := decide (0 < m.a ∧ 0 < m.det)
def Sym2.inverse (m : Sym2) : Sym2 := ⟨m.c/m.det,-m.b/m.det,m.a/m.det⟩

theorem symmetric_dot (m : Sym2) (u v : V) : dot u (m.mul v) = dot v (m.mul u) := by
  simp only [dot,Sym2.mul]; ring

theorem dot_comm (u v : V) : dot u v = dot v u := by simp only [dot]; ring

theorem dot_add_scaled (u v d : V) (t : ℚ) : dot (add u (scale t v)) d = dot u d+t*dot v d := by
  simp only [dot,add,scale]; ring

theorem determinant_inverse (m : Sym2) (u : V) (h : m.det ≠ 0) :
    m.inverse.mul (m.mul u) = u := by
  apply Prod.ext <;> simp only [Sym2.mul,Sym2.inverse]
  · field_simp [h]; unfold Sym2.det; ring
  · field_simp [h]; unfold Sym2.det; ring

theorem positive_form_scaled (m : Sym2) (u : V) :
    m.a*dot u (m.mul u) = (m.a*u.1+m.b*u.2)^2+m.det*u.2^2 := by
  simp only [dot,Sym2.mul,Sym2.det]; ring

theorem positive_form (m : Sym2) (u : V) (ha : 0 < m.a) (hd : 0 < m.det) :
    0 ≤ dot u (m.mul u) := by
  have h : 0 ≤ m.a*dot u (m.mul u) := by rw [positive_form_scaled]; positivity
  exact nonneg_of_mul_nonneg_right h ha

structure Quad where
  h : Sym2
  center : V
  deriving DecidableEq, Repr

def Quad.value (m : Quad) (x : V) : ℚ := dot (sub x m.center) (m.h.mul (sub x m.center))/2
def Quad.grad (m : Quad) (x : V) : V := m.h.mul (sub x m.center)
def Quad.hvp (m : Quad) (v : V) : V := m.h.mul v

def correlated : Quad := ⟨⟨2,1,3⟩,(1,-2)⟩
def stiff : Quad := ⟨⟨1,0,10000⟩,(0,0)⟩
def saddle : Quad := ⟨⟨1,0,-1⟩,(0,0)⟩
def rankDeficient : Quad := ⟨⟨1,0,0⟩,(0,0)⟩

theorem quadratic_expansion (m : Quad) (x d : V) (t : ℚ) :
    m.value (add x (scale t d)) = m.value x + t*dot (m.grad x) d + t^2*dot d (m.hvp d)/2 := by
  simp only [Quad.value,Quad.grad,Quad.hvp,add,sub,scale,dot,Sym2.mul]; ring

theorem gradient_expansion (m : Quad) (x d : V) (t : ℚ) :
    m.grad (add x (scale t d)) = add (m.grad x) (scale t (m.hvp d)) := by
  apply Prod.ext <;> simp only [Quad.grad,Quad.hvp,add,sub,scale,Sym2.mul] <;> ring

theorem center_stationary (m : Quad) : m.grad m.center = (0,0) := by
  simp [Quad.grad,Sym2.mul,sub]

theorem center_minimal (m : Quad) (x : V) (ha : 0 < m.h.a) (hd : 0 < m.h.det) :
    m.value m.center ≤ m.value x := by
  have h := positive_form m.h (sub x m.center) ha hd
  have hz : m.value m.center = 0 := by simp [Quad.value,dot,Sym2.mul,sub]
  rw [hz]; exact div_nonneg h (by norm_num)

/-- Closed analytic oracle. Rationals have no NaN or infinity representation.
The model tag and coordinate layout are checked before evaluation. -/
inductive Model where
  | empty | correlated | stiff | saddle | rankDeficient
  deriving DecidableEq, Repr

def Model.layout : Model → List String
  | .empty => []
  | _ => ["x","y"]

def Model.quad : Model → Quad
  | .correlated => AxiomInfer.PreRustReference.correlated
  | .stiff => AxiomInfer.PreRustReference.stiff
  | .saddle => AxiomInfer.PreRustReference.saddle
  | .rankDeficient => AxiomInfer.PreRustReference.rankDeficient
  | .empty => ⟨⟨0,0,0⟩,(0,0)⟩

structure OracleResult where
  value : ℚ
  gradient : List ℚ
  hessian : List (List ℚ)
  hvp : List ℚ
  deriving DecidableEq, Repr

def listV (v : V) : List ℚ := [v.1,v.2]
def eval (expected actual : Model) (layout : List String) (x v : List ℚ) : Option OracleResult :=
  if expected != actual || layout != actual.layout then none else
  match actual,x,v with
  | .empty,[],[] => some ⟨0,[],[],[]⟩
  | .empty,_,_ => none
  | m,[x,y],[u,v] =>
    let q := m.quad
    some ⟨q.value (x,y),listV (q.grad (x,y)),[[q.h.a,q.h.b],[q.h.b,q.h.c]],listV (q.hvp (u,v))⟩
  | _,_,_ => none

theorem oracle_wrong_model (expected actual : Model) (layout : List String) (x v : List ℚ)
    (h : expected ≠ actual) : eval expected actual layout x v = none := by simp [eval,h]
theorem oracle_wrong_layout (m : Model) (layout : List String) (x v : List ℚ)
    (h : layout ≠ m.layout) : eval m m layout x v = none := by simp [eval,h]
theorem oracle_empty : eval .empty .empty [] [] [] = some ⟨0,[],[],[]⟩ := rfl

theorem oracle_nonempty (m : Model) (x y u v : ℚ) (h : m ≠ .empty) :
    eval m m m.layout [x,y] [u,v] = some ⟨m.quad.value (x,y),listV (m.quad.grad (x,y)),
      [[m.quad.h.a,m.quad.h.b],[m.quad.h.b,m.quad.h.c]],listV (m.quad.hvp (u,v))⟩ := by
  cases m <;> simp_all [eval]

/-- Checked Armijo trials, ordered from largest to smallest by the caller.
A returned point strictly descends; exhaustion returns no point. -/
def armijo (m : Quad) (x d : V) (c : ℚ) : List ℚ → Option V
  | [] => none
  | t::ts =>
    let y := add x (scale t d)
    if 0 < c ∧ c < 1 ∧ 0 < t ∧ dot (m.grad x) d < 0 ∧
       m.value y ≤ m.value x+c*t*dot (m.grad x) d then some y
    else armijo m x d c ts

theorem armijo_empty (m : Quad) (x d : V) (c : ℚ) : armijo m x d c [] = none := rfl

theorem armijo_descent (m : Quad) (x d y : V) (c : ℚ) (ts : List ℚ)
    (h : armijo m x d c ts = some y) : m.value y < m.value x := by
  induction ts with
  | nil => simp [armijo] at h
  | cons t ts ih =>
    simp only [armijo] at h
    split at h
    · rename_i ht
      rcases ht with ⟨hc,_,ht,hg,ha⟩
      cases h
      exact lt_of_le_of_lt ha (by linarith [mul_neg_of_pos_of_neg (mul_pos hc ht) hg])
    · exact ih h

/-- Exact positive-curvature line minimizer. Does not accept zero/negative curvature. -/
def exactLine (m : Quad) (x d : V) : Option ℚ :=
  let gd := dot (m.grad x) d
  let dhd := dot d (m.hvp d)
  if gd < 0 ∧ 0 < dhd then some (-gd/dhd) else none

theorem exact_line_stationary (m : Quad) (x d : V) (t : ℚ) (h : exactLine m x d = some t) :
    dot (m.grad (add x (scale t d))) d = 0 := by
  simp only [exactLine] at h
  split at h
  · rename_i hgood
    have hn : dot d (m.hvp d) ≠ 0 := ne_of_gt hgood.2
    cases h
    rw [gradient_expansion,dot_add_scaled,dot_comm (m.hvp d) d]
    field_simp [hn]
    ring
  · contradiction

end AxiomInfer.PreRustReference

import Init.Data.UInt.Lemmas
import Init.Data.Nat.Div.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
namespace AxiomInfer.L4Campaign.Round99

/-! A restricted word MIR language. Values have explicit dynamic tags; reads
from an absent or wrongly tagged register fail. The accepted graphs below
fix the typed declarations and every storage marker. Storage markers are
retained in the syntax but are not a Rust memory/lifetime model: optimized
MIR may elide them or end storage on an unentered branch. Value initialization
and projections are checked by the operational semantics. -/

inductive Result where
  | invalidBound | retry | rank (n : Nat)
  | encoded (words : List Nat) | address (fields : List Nat)
  deriving DecidableEq, BEq, Repr

inductive Val where
  | word (n : Nat) | flag (b : Bool) | pair (n : Nat) (overflow : Bool)
  | fields (xs : List Nat) | result (r : Result)
  deriving DecidableEq, BEq, Repr

abbrev State := Nat → Option Val

def put (s : State) (i : Nat) (v : Val) : State := fun j => if i = j then some v else s j

theorem put_same (s : State) (i : Nat) (v : Val) : put s i v i = some v := by simp [put]
theorem put_diff (s : State) (i j : Nat) (v : Val) (h : i ≠ j) : put s i v j = s j := by simp [put,h]

attribute [simp] put_same put_diff

def empty : State := fun _ => none

inductive Operand where
  | reg (i : Nat) | lit (n : Nat)
  deriving DecidableEq, BEq, Repr

def readWord (s : State) : Operand → Option Nat
  | .lit n => some n
  | .reg i => match s i with | some (.word n) => some n | _ => none

def readFlag (s : State) (i : Nat) : Option Bool :=
  match s i with | some (.flag b) => some b | _ => none

def readPair (s : State) (i : Nat) : Option (Nat × Bool) :=
  match s i with | some (.pair n b) => some (n,b) | _ => none

def project : List Nat → Nat → Option Nat
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, j+1 => project xs j

def readField (s : State) (i j : Nat) : Option Nat :=
  match s i with | some (.fields xs) => project xs j | _ => none

inductive Arithmetic where
  | add | mul | div | rem
  deriving DecidableEq, BEq, Repr

def compute : Arithmetic → Nat → Nat → Option Nat
  | .add, a,b => some (a+b)
  | .mul, a,b => some (a*b)
  | .div, a,b => if b = 0 then none else some (a/b)
  | .rem, a,b => if b = 0 then none else some (a%b)

inductive Compare where
  | gt | ge
  deriving DecidableEq, BEq, Repr

def compareWord : Compare → Nat → Nat → Bool
  | .gt, a,b => decide (a>b)
  | .ge, a,b => decide (a≥b)

inductive Instr where
  | storageLive (i : Nat) | storageDead (i : Nat)
  | cast (dst : Nat) (src : Operand) (bits : Nat)
  | field (dst src index : Nat)
  | compare (dst : Nat) (op : Compare) (a b : Operand)
  | arithmetic (dst : Nat) (op : Arithmetic) (bits : Nat) (a b : Operand)
  | overflow (dst : Nat) (op : Arithmetic) (bits : Nat) (a b : Operand)
  | pairWord (dst src : Nat)
  | resultConst (r : Result) | resultRank (src : Nat)
  | resultFields (isAddress : Bool) (regs : List Nat)
  deriving DecidableEq, BEq, Repr

def step (s : State) : Instr → Option State
  | .storageLive _ => some s
  | .storageDead _ => some s
  | .cast dst src bits => do
    let n ← readWord s src
    pure (put s dst (.word (n % 2^bits)))
  | .field dst src j => (readField s src j).map fun n => put s dst (.word n)
  | .compare dst op a b => do
    let x ← readWord s a
    let y ← readWord s b
    pure (put s dst (.flag (compareWord op x y)))
  | .arithmetic dst op bits a b => do
    let x ← readWord s a
    let y ← readWord s b
    let n ← compute op x y
    if n < 2^bits then pure (put s dst (.word n)) else none
  | .overflow dst op bits a b => do
    let x ← readWord s a
    let y ← readWord s b
    let n ← compute op x y
    pure (put s dst (.pair (n % 2^bits) (decide (2^bits ≤ n))))
  | .pairWord dst src => (readPair s src).map fun p => put s dst (.word p.1)
  | .resultConst r => some (put s 0 (.result r))
  | .resultRank i => (readWord s (.reg i)).map fun n => put s 0 (.result (.rank n))
  | .resultFields addr regs => do
    let xs ← regs.mapM (fun i => readWord s (.reg i))
    pure (put s 0 (.result (if addr then .address xs else .encoded xs)))

def steps : List Instr → State → Option State
  | [], s => some s
  | i::is, s => (step s i).bind (steps is)

theorem steps_append (xs ys : List Instr) (s : State) :
    steps (xs ++ ys) s = (steps xs s).bind (steps ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append,steps]
    cases step s i with
    | none => rfl
    | some s' => exact ih s'

theorem cast_known (s : State) (dst bits n : Nat) (src : Operand)
    (hr : readWord s src = some n) (hf : n < 2^bits) :
    step s (.cast dst src bits) = some (put s dst (.word n)) := by
  simp [step,hr,Nat.mod_eq_of_lt hf]

theorem overflow_mul_known (s : State) (dst bits x y : Nat) (a b : Operand)
    (ha : readWord s a = some x) (hb : readWord s b = some y) (hf : x*y < 2^bits) :
    step s (.overflow dst .mul bits a b) = some (put s dst (.pair (x*y) false)) := by
  simp [step,ha,hb,compute,Nat.mod_eq_of_lt hf,Nat.not_le.mpr hf]

theorem overflow_add_known (s : State) (dst bits x y : Nat) (a b : Operand)
    (ha : readWord s a = some x) (hb : readWord s b = some y) (hf : x+y < 2^bits) :
    step s (.overflow dst .add bits a b) = some (put s dst (.pair (x+y) false)) := by
  simp [step,ha,hb,compute,Nat.mod_eq_of_lt hf,Nat.not_le.mpr hf]

theorem arithmetic_div_known (s : State) (dst bits x y : Nat) (a b : Operand)
    (ha : readWord s a = some x) (hb : readWord s b = some y) (hy : y ≠ 0) (hf : x/y < 2^bits) :
    step s (.arithmetic dst .div bits a b) = some (put s dst (.word (x/y))) := by
  simp [step,ha,hb,compute,hy,hf]

theorem arithmetic_rem_known (s : State) (dst bits x y : Nat) (a b : Operand)
    (ha : readWord s a = some x) (hb : readWord s b = some y) (hy : y ≠ 0) (hf : x%y < 2^bits) :
    step s (.arithmetic dst .rem bits a b) = some (put s dst (.word (x%y))) := by
  simp [step,ha,hb,compute,hy,hf]

inductive Term where
  | zero (src zeroTarget otherTarget : Nat)
  | branch (src falseTarget trueTarget : Nat)
  | assertNoOverflow (src target : Nat)
  | jump (target : Nat) | ret
  deriving DecidableEq, BEq, Repr

structure Block where
  code : List Instr
  term : Term
  deriving DecidableEq, BEq, Repr

abbrev Program := List (Nat × Block)

def lookup (pc : Nat) : Program → Option Block
  | [] => none
  | (n,b)::bs => if pc = n then some b else lookup pc bs

inductive Control where
  | next (pc : Nat) (state : State)
  | done (result : Result)

def advance (p : Program) (pc : Nat) (s : State) : Option Control := do
  let block ← lookup pc p
  let s' ← steps block.code s
  match block.term with
  | .ret => match s' 0 with | some (.result r) => some (.done r) | _ => none
  | .jump next => some (.next next s')
  | .zero src z nz => do
    let n ← readWord s' (.reg src)
    pure (.next (if n = 0 then z else nz) s')
  | .branch src f t => do
    let b ← readFlag s' src
    pure (.next (if b then t else f) s')
  | .assertNoOverflow src next => do
    let (_,b) ← readPair s' src
    if b then none else some (.next next s')

theorem advance_assert_ok (p : Program) (pc src next n : Nat) (s s' : State) (code : List Instr)
    (hl : lookup pc p = some ⟨code,.assertNoOverflow src next⟩)
    (hs : steps code s = some s') (hp : readPair s' src = some (n,false)) :
    advance p pc s = some (.next next s') := by
  simp [advance,hl,hs,hp]

theorem advance_return_ok (p : Program) (pc : Nat) (s s' : State) (code : List Instr) (r : Result)
    (hl : lookup pc p = some ⟨code,.ret⟩) (hs : steps code s = some s') (hr : s' 0 = some (.result r)) :
    advance p pc s = some (.done r) := by
  simp [advance,hl,hs,hr]

def execute (p : Program) : Nat → Nat → State → Option Result
  | 0, _, _ => none
  | fuel+1, pc, s =>
    match advance p pc s with
    | none => none
    | some (.done r) => some r
    | some (.next next s') => execute p fuel next s'

theorem execute_next (p : Program) (fuel pc next : Nat) (s s' : State)
    (h : advance p pc s = some (.next next s')) :
    execute p (fuel+1) pc s = execute p fuel next s' := by simp [execute,h]

theorem execute_done (p : Program) (fuel pc : Nat) (s : State) (r : Result)
    (h : advance p pc s = some (.done r)) : execute p (fuel+1) pc s = some r := by simp [execute,h]

def run (p : Program) (s : State) : Option Result := execute p 12 0 s

inductive Token where
  | start (n : Nat) | close | instruction (i : Instr) | terminator (t : Term)
  deriving DecidableEq, BEq, Repr

def tokenize (text : String) : List String :=
  ((text.splitOn "\n").map fun line => line.trimAscii.toString).filter (· != "")

def blockTokens : List Token → List Instr → Option (Block × List Token)
  | .instruction i::ts, acc => blockTokens ts (i::acc)
  | .terminator t::.close::ts, acc => some (⟨acc.reverse,t⟩,ts)
  | _, _ => none

def blocks : Nat → List Token → Option Program
  | 0, [.close] => some []
  | 0, _ => none
  | fuel+1, .start n::ts => do
    let (b,rest) ← blockTokens ts []
    let more ← blocks fuel rest
    pure ((n,b)::more)
  | _, _ => none

/-- A nonzero divisor and multiplication by the quotient cannot exceed the
original numerator. This is the exact unsigned cutoff bound, not a float bound. -/
theorem quotient_product_bound (n d : Nat) : n / d * d ≤ n := Nat.div_mul_le_self n d

theorem remainder_fits_word (n d bits : Nat) (h : n < 2^bits) : n%d < 2^bits :=
  Nat.lt_of_le_of_lt (Nat.mod_le n d) h

theorem cast_exact (n bits : Nat) (h : n < 2^bits) : n % 2^bits = n := Nat.mod_eq_of_lt h

theorem read_put_word (s : State) (i n : Nat) : readWord (put s i (.word n)) (.reg i) = some n := by simp [readWord,put]

theorem read_put_flag (s : State) (i : Nat) (b : Bool) : readFlag (put s i (.flag b)) i = some b := by simp [readFlag,put]

theorem read_put_other (s : State) (i j : Nat) (v : Val) (h : i ≠ j) : put s i v j = s j := by simp [put,h]

theorem empty_word_uninitialized (i : Nat) : readWord empty (.reg i) = none := rfl

theorem empty_flag_uninitialized (i : Nat) : readFlag empty i = none := rfl

theorem wrong_word_tag (s : State) (i : Nat) (b : Bool) : readWord (put s i (.flag b)) (.reg i) = none := by simp [readWord,put]

theorem div_zero_rejected (n : Nat) : compute .div n 0 = none := rfl

theorem rem_zero_rejected (n : Nat) : compute .rem n 0 = none := rfl

end AxiomInfer.L4Campaign.Round99

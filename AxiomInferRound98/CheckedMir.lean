import Init.Data.SInt.Lemmas
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
namespace AxiomInfer.L4Campaign.Round98

/-! A deliberately small checked decoder for the pinned textual release MIR.
It accepts only the three signed i64 checked operations. Instructions, local
projections, branch targets, storage markers and return constructors are decoded
into a typed control-flow program. The proof is about this executable language;
Rust lowering, MIR text fidelity and cold_path semantics remain assumptions. -/

inductive Op where
  | add | sub | mul
  deriving DecidableEq, BEq, Repr

def name : Op → String
  | .add => "add" | .sub => "sub" | .mul => "mul"

def exactValue (op : Op) (a b : Int64) : Int :=
  match op with
  | .add => a.toInt + b.toInt
  | .sub => a.toInt - b.toInt
  | .mul => a.toInt * b.toInt

def wrapped (op : Op) (a b : Int64) : Int64 :=
  match op with
  | .add => a+b | .sub => a-b | .mul => a*b

def fits (x : Int) : Prop := -2^63 ≤ x ∧ x < 2^63
instance (x : Int) : Decidable (fits x) := inferInstanceAs (Decidable (_ ∧ _))

def reference (op : Op) (a b : Int64) : Option Int64 :=
  if fits (exactValue op a b) then some (Int64.ofInt (exactValue op a b)) else none

def pair (op : Op) (a b : Int64) : Int64 × Bool :=
  (wrapped op a b, decide (¬ fits (exactValue op a b)))

inductive Slot where
  | word | flag | pair
  deriving DecidableEq, BEq, Repr

inductive Instr where
  | live (s : Slot) | dead (s : Slot)
  | overflow (op : Op) | projectWord | projectFlag
  | noneResult | someResult
  deriving DecidableEq, BEq, Repr

inductive Term where
  | branch (zeroTarget otherwise : Nat)
  | jump (target : Nat)
  | cold (target : Nat)
  | ret
  deriving DecidableEq, BEq, Repr

structure Block where
  code : List Instr
  term : Term
  deriving DecidableEq, BEq, Repr

abbrev Program := List (Nat × Block)

/-- The expected typed graph, not the original text. Its execution is
proved below for all pairs of signed 64-bit inputs. -/
def graph (op : Op) : Program :=
  [(0, ⟨[.live .pair, .overflow op, .live .word, .projectWord,
         .live .flag, .projectFlag, .dead .pair], .branch 4 2⟩),
   (1, ⟨[.dead .flag, .dead .word], .ret⟩),
   (2, ⟨[], .cold 3⟩),
   (3, ⟨[.noneResult], .jump 1⟩),
   (4, ⟨[.someResult], .jump 1⟩)]

/-- A live but uninitialized local differs from a dead local. The outer
Option in the executor represents a rejected execution, not Rust None. -/
structure State where
  word : Option (Option Int64) := none
  flag : Option (Option Bool) := none
  product : Option (Option (Int64 × Bool)) := none
  output : Option (Option Int64) := none
  deriving Repr

def enter {α : Type} : Option (Option α) → Option (Option (Option α))
  | none => some (some none)
  | some _ => none

def leave {α : Type} : Option (Option α) → Option (Option (Option α))
  | some _ => some none
  | none => none

def assign {α : Type} (x : α) : Option (Option α) → Option (Option (Option α))
  | some _ => some (some (some x))
  | none => none

def read {α : Type} (s : Option (Option α)) : Option α := s.join

def step (a b : Int64) (s : State) : Instr → Option State
  | .live .word => (enter s.word).map fun w => {s with word := w}
  | .live .flag => (enter s.flag).map fun w => {s with flag := w}
  | .live .pair => (enter s.product).map fun w => {s with product := w}
  | .dead .word => (leave s.word).map fun w => {s with word := w}
  | .dead .flag => (leave s.flag).map fun w => {s with flag := w}
  | .dead .pair => (leave s.product).map fun w => {s with product := w}
  | .overflow op => (assign (pair op a b) s.product).map fun p => {s with product := p}
  | .projectWord => do
      let p ← read s.product
      let w ← assign p.1 s.word
      pure {s with word := w}
  | .projectFlag => do
      let p ← read s.product
      let w ← assign p.2 s.flag
      pure {s with flag := w}
  | .noneResult => some {s with output := some none}
  | .someResult => (read s.word).map fun w => {s with output := some (some w)}

def steps (a b : Int64) : List Instr → State → Option State
  | [], s => some s
  | i::is, s => (step a b s i).bind (steps a b is)

def lookup (pc : Nat) : Program → Option Block
  | [] => none
  | (n,b)::bs => if pc = n then some b else lookup pc bs

def execute (a b : Int64) (p : Program) : Nat → Nat → State → Option (Option Int64)
  | 0, _, _ => none
  | fuel+1, pc, s => do
      let block ← lookup pc p
      let s' ← steps a b block.code s
      match block.term with
      | .ret => s'.output
      | .jump next => execute a b p fuel next s'
      | .cold next => execute a b p fuel next s'
      | .branch zeroTarget otherwise => do
          let over ← read s'.flag
          execute a b p fuel (if over then otherwise else zeroTarget) s'

def run (a b : Int64) (p : Program) : Option (Option Int64) := execute a b p 5 0 {}

inductive Token where
  | start (n : Nat) | close | instruction (i : Instr) | terminator (t : Term)
  deriving DecidableEq, BEq, Repr

/-- No unknown or ignored instruction is permitted. Local names and types
are part of this restricted grammar; unsupported numbering fails closed. -/
def token : String → Option Token
  | "bb0: {" => some (.start 0)
  | "bb1: {" => some (.start 1)
  | "bb2: {" => some (.start 2)
  | "bb3: {" => some (.start 3)
  | "bb4: {" => some (.start 4)
  | "}" => some .close
  | "StorageLive(_5);" => some (.instruction (.live .pair))
  | "StorageLive(_3);" => some (.instruction (.live .word))
  | "StorageLive(_4);" => some (.instruction (.live .flag))
  | "StorageDead(_5);" => some (.instruction (.dead .pair))
  | "StorageDead(_3);" => some (.instruction (.dead .word))
  | "StorageDead(_4);" => some (.instruction (.dead .flag))
  | "_5 = AddWithOverflow(copy _1, copy _2);" => some (.instruction (.overflow .add))
  | "_5 = SubWithOverflow(copy _1, copy _2);" => some (.instruction (.overflow .sub))
  | "_5 = MulWithOverflow(copy _1, copy _2);" => some (.instruction (.overflow .mul))
  | "_3 = copy (_5.0: i64);" => some (.instruction .projectWord)
  | "_4 = copy (_5.1: bool);" => some (.instruction .projectFlag)
  | "_0 = const Option::<i64>::None;" => some (.instruction .noneResult)
  | "_0 = Option::<i64>::Some(copy _3);" => some (.instruction .someResult)
  | "switchInt(copy _4) -> [0: bb4, otherwise: bb2];" => some (.terminator (.branch 4 2))
  | "goto -> bb1;" => some (.terminator (.jump 1))
  | "_6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];" => some (.terminator (.cold 3))
  | "return;" => some (.terminator .ret)
  | _ => none

/-- Parse the exact typed declaration grammar, not arbitrary skipped text. -/
def header (op : Op) : List String :=
  ["fn " ++ name op ++ "64(_1: i64, _2: i64) -> Option<i64> {",
   "debug a => _1;", "debug b => _2;", "let mut _0: std::option::Option<i64>;",
   "scope 1 (inlined core::num::<impl i64>::checked_" ++ name op ++ ") {",
   "let _3: i64;", "let _4: bool;", "let mut _5: (i64, bool);", "scope 2 {",
   "scope 5 (inlined std::intrinsics::unlikely) {", "let _6: ();", "}", "}",
   "scope 3 (inlined core::num::<impl i64>::overflowing_" ++ name op ++ ") {",
   "scope 4 {", "}", "}", "}"]

/-- Text normalization only drops blank lines and ASCII boundary whitespace.
The normalized line list is also independently checked in the kernel. -/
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

def decodeLines (op : Op) (lines : List String) : Option Program := do
  if lines.take (header op).length != header op then none else
    let ts ← (lines.drop (header op).length).mapM token
    blocks 5 ts

/-- The checked translation returns a program only when the decoded graph
is the typed graph proved correct for the requested function. -/
def checkedLines (op : Op) (lines : List String) : Option Program := do
  let p ← decodeLines op lines
  if p = graph op then some p else none

def checked (op : Op) (text : String) : Option Program := checkedLines op (tokenize text)

def runLines (op : Op) (lines : List String) (a b : Int64) : Option (Option Int64) :=
  (checkedLines op lines).bind (run a b)

def runText (op : Op) (text : String) (a b : Int64) : Option (Option Int64) :=
  (checked op text).bind (run a b)

theorem checked_lines_graph (op : Op) (lines : List String) (p : Program)
    (h : checkedLines op lines = some p) : p = graph op := by
  unfold checkedLines at h
  cases hd : decodeLines op lines with
  | none => simp [hd] at h
  | some q =>
    by_cases he : q = graph op
    · simpa [hd,he] using h.symm
    · simp [hd,he] at h

theorem checked_graph (op : Op) (text : String) (p : Program)
    (h : checked op text = some p) : p = graph op :=
  checked_lines_graph op (tokenize text) p h

theorem wrap_exact (op : Op) (a b : Int64) (h : fits (exactValue op a b)) :
    (wrapped op a b).toInt = exactValue op a b := by
  cases op with
  | add =>
    change fits (a.toInt+b.toInt) at h
    change (a+b).toInt = a.toInt+b.toInt
    rw [Int64.toInt_add]
    exact Int.bmod_eq_of_le h.1 h.2
  | sub =>
    change fits (a.toInt-b.toInt) at h
    change (a-b).toInt = a.toInt-b.toInt
    rw [Int64.toInt_sub]
    exact Int.bmod_eq_of_le h.1 h.2
  | mul =>
    change fits (a.toInt*b.toInt) at h
    change (a*b).toInt = a.toInt*b.toInt
    rw [Int64.toInt_mul]
    exact Int.bmod_eq_of_le h.1 h.2

theorem graph_execution (op : Op) (a b : Int64) :
    run a b (graph op) = some (reference op a b) := by
  by_cases h : fits (exactValue op a b)
  · have hw : wrapped op a b = Int64.ofInt (exactValue op a b) :=
      Int64.toInt_inj.mp (by rw [wrap_exact op a b h, Int64.toInt_ofInt_of_le h.1 h.2])
    simp [run, graph, execute, lookup, steps, step, enter, leave, assign, read,
      pair, reference, h, hw]
  · simp [run, graph, execute, lookup, steps, step, enter, leave, assign, read,
      pair, reference, h]

theorem accepted_lines_execution (op : Op) (lines : List String) (p : Program) (a b : Int64)
    (h : checkedLines op lines = some p) : runLines op lines a b = some (reference op a b) := by
  simp [runLines, h, checked_lines_graph op lines p h, graph_execution]

theorem accepted_execution (op : Op) (text : String) (p : Program) (a b : Int64)
    (h : checked op text = some p) : run a b p = some (reference op a b) := by
  rw [checked_graph op text p h, graph_execution]

theorem accepted_text_execution (op : Op) (text : String) (p : Program) (a b : Int64)
    (h : checked op text = some p) : runText op text a b = some (reference op a b) := by
  simp [runText, h, accepted_execution op text p a b h]

theorem accepted_no_trap (op : Op) (text : String) (p : Program) (a b : Int64)
    (h : checked op text = some p) : runText op text a b ≠ none := by
  rw [accepted_text_execution op text p a b h]
  exact Option.some_ne_none _

theorem accepted_overflow_iff (op : Op) (text : String) (p : Program) (a b : Int64)
    (h : checked op text = some p) :
    runText op text a b = some none ↔ ¬ fits (exactValue op a b) := by
  rw [accepted_text_execution op text p a b h]
  by_cases hf : fits (exactValue op a b) <;> simp [reference,hf]

theorem accepted_result_exact (op : Op) (text : String) (p : Program) (a b c : Int64)
    (h : checked op text = some p) (hr : runText op text a b = some (some c)) :
    c.toInt = exactValue op a b := by
  rw [accepted_text_execution op text p a b h] at hr
  by_cases hf : fits (exactValue op a b)
  · have he : Int64.ofInt (exactValue op a b) = c := by simpa [reference,hf] using hr
    rw [← he, Int64.toInt_ofInt_of_le hf.1 hf.2]
  · simp [reference,hf] at hr

theorem rejected_text (op : Op) (text : String) (a b : Int64)
    (h : checked op text = none) : runText op text a b = none := by
  simp [runText,h]

end AxiomInfer.L4Campaign.Round98

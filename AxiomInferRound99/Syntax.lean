import AxiomInferRound99.WordProgram

set_option autoImplicit false
set_option maxRecDepth 8192
namespace AxiomInfer.L4Campaign.Round99

inductive Kind where
  | rank | encode | decode
  deriving DecidableEq, BEq, Repr

def rankHeader : List String := ["fn bounded_rank(_1: u128, _2: u64) -> RankResult {", "debug bound => _1;", "debug word => _2;", "let mut _0: RankResult;", "let mut _3: bool;", "let _4: u128;", "let mut _6: u128;", "let mut _7: (u128, bool);", "let mut _8: bool;", "let mut _9: u64;", "let mut _10: u128;", "scope 1 {", "debug w => _4;", "let _5: u128;", "scope 2 {", "debug cutoff => _5;", "}", "}", "scope 3 (inlined convert::num::<impl From<u64> for u128>::from) {", "}"]

def rankToken : String → Option Token
  | "bb0: {" => some (.start 0)
  | "switchInt(copy _1) -> [0: bb2, otherwise: bb1];" => some (.terminator (.zero 1 2 1))
  | "bb1: {" => some (.start 1)
  | "StorageLive(_3);" => some (.instruction (.storageLive 3))
  | "_3 = Gt(copy _1, const 18446744073709551616_u128);" => some (.instruction (.compare 3 .gt (.reg 1) (.lit (2^64))))
  | "switchInt(move _3) -> [0: bb3, otherwise: bb2];" => some (.terminator (.branch 3 3 2))
  | "bb2: {" => some (.start 2)
  | "_0 = const RankResult::InvalidBound;" => some (.instruction (.resultConst .invalidBound))
  | "StorageDead(_3);" => some (.instruction (.storageDead 3))
  | "goto -> bb8;" => some (.terminator (.jump 8))
  | "bb3: {" => some (.start 3)
  | "StorageLive(_4);" => some (.instruction (.storageLive 4))
  | "_4 = copy _2 as u128 (IntToInt);" => some (.instruction (.cast 4 (.reg 2) 128))
  | "StorageLive(_5);" => some (.instruction (.storageLive 5))
  | "StorageLive(_6);" => some (.instruction (.storageLive 6))
  | "_6 = Div(const 18446744073709551616_u128, copy _1);" => some (.instruction (.arithmetic 6 .div 128 (.lit (2^64)) (.reg 1)))
  | "_7 = MulWithOverflow(copy _6, copy _1);" => some (.instruction (.overflow 7 .mul 128 (.reg 6) (.reg 1)))
  | "assert(!move (_7.1: bool), \"attempt to compute `{} * {}`, which would overflow\", move _6, copy _1) -> [success: bb4, unwind continue];" => some (.terminator (.assertNoOverflow 7 4))
  | "bb4: {" => some (.start 4)
  | "_5 = move (_7.0: u128);" => some (.instruction (.pairWord 5 7))
  | "StorageDead(_6);" => some (.instruction (.storageDead 6))
  | "StorageLive(_8);" => some (.instruction (.storageLive 8))
  | "_8 = Ge(copy _4, copy _5);" => some (.instruction (.compare 8 .ge (.reg 4) (.reg 5)))
  | "switchInt(move _8) -> [0: bb6, otherwise: bb5];" => some (.terminator (.branch 8 6 5))
  | "bb5: {" => some (.start 5)
  | "_0 = const RankResult::Retry;" => some (.instruction (.resultConst .retry))
  | "goto -> bb7;" => some (.terminator (.jump 7))
  | "bb6: {" => some (.start 6)
  | "StorageLive(_9);" => some (.instruction (.storageLive 9))
  | "StorageLive(_10);" => some (.instruction (.storageLive 10))
  | "_10 = Rem(copy _4, copy _1);" => some (.instruction (.arithmetic 10 .rem 128 (.reg 4) (.reg 1)))
  | "_9 = move _10 as u64 (IntToInt);" => some (.instruction (.cast 9 (.reg 10) 64))
  | "StorageDead(_10);" => some (.instruction (.storageDead 10))
  | "_0 = RankResult::Rank(move _9);" => some (.instruction (.resultRank 9))
  | "StorageDead(_9);" => some (.instruction (.storageDead 9))
  | "bb7: {" => some (.start 7)
  | "StorageDead(_8);" => some (.instruction (.storageDead 8))
  | "StorageDead(_5);" => some (.instruction (.storageDead 5))
  | "StorageDead(_4);" => some (.instruction (.storageDead 4))
  | "bb8: {" => some (.start 8)
  | "return;" => some (.terminator (.ret))
  | "}" => some (.close)
  | _ => none

def rankGraph : Program :=
  [(0, ⟨[], .zero 1 2 1⟩),
   (1, ⟨[.storageLive 3, .compare 3 .gt (.reg 1) (.lit (2^64))], .branch 3 3 2⟩),
   (2, ⟨[.resultConst .invalidBound, .storageDead 3], .jump 8⟩),
   (3, ⟨[.storageDead 3, .storageLive 4, .cast 4 (.reg 2) 128, .storageLive 5, .storageLive 6, .arithmetic 6 .div 128 (.lit (2^64)) (.reg 1), .overflow 7 .mul 128 (.reg 6) (.reg 1)], .assertNoOverflow 7 4⟩),
   (4, ⟨[.pairWord 5 7, .storageDead 6, .storageLive 8, .compare 8 .ge (.reg 4) (.reg 5)], .branch 8 6 5⟩),
   (5, ⟨[.resultConst .retry], .jump 7⟩),
   (6, ⟨[.storageLive 9, .storageLive 10, .arithmetic 10 .rem 128 (.reg 4) (.reg 1), .cast 9 (.reg 10) 64, .storageDead 10, .resultRank 9, .storageDead 9], .jump 7⟩),
   (7, ⟨[.storageDead 8, .storageDead 5, .storageDead 4], .jump 8⟩),
   (8, ⟨[], .ret⟩)]

def encodeHeader : List String := ["fn encode_address(_1: DrawAddress) -> [u64; 4] {", "debug a => _1;", "let mut _0: [u64; 4];", "let mut _2: u64;", "let mut _3: u64;", "let mut _4: u64;", "let mut _5: u64;", "let mut _6: u32;", "let mut _7: (u64, bool);", "let mut _8: u64;", "let mut _9: u32;", "let mut _10: (u64, bool);", "let mut _11: u64;", "let mut _12: u64;", "scope 1 (inlined convert::num::<impl From<u32> for u64>::from) {", "}", "scope 2 (inlined convert::num::<impl From<u32> for u64>::from) {", "}"]

def encodeToken : String → Option Token
  | "bb0: {" => some (.start 0)
  | "StorageLive(_2);" => some (.instruction (.storageLive 2))
  | "_2 = copy (_1.0: u64);" => some (.instruction (.field 2 1 0))
  | "StorageLive(_3);" => some (.instruction (.storageLive 3))
  | "StorageLive(_4);" => some (.instruction (.storageLive 4))
  | "StorageLive(_5);" => some (.instruction (.storageLive 5))
  | "StorageLive(_6);" => some (.instruction (.storageLive 6))
  | "_6 = copy (_1.1: u32);" => some (.instruction (.field 6 1 1))
  | "_5 = copy _6 as u64 (IntToInt);" => some (.instruction (.cast 5 (.reg 6) 64))
  | "StorageDead(_6);" => some (.instruction (.storageDead 6))
  | "_7 = MulWithOverflow(copy _5, const 4294967296_u64);" => some (.instruction (.overflow 7 .mul 64 (.reg 5) (.lit (2^32))))
  | "assert(!move (_7.1: bool), \"attempt to compute `{} * {}`, which would overflow\", move _5, const 4294967296_u64) -> [success: bb1, unwind continue];" => some (.terminator (.assertNoOverflow 7 1))
  | "bb1: {" => some (.start 1)
  | "_4 = move (_7.0: u64);" => some (.instruction (.pairWord 4 7))
  | "StorageDead(_5);" => some (.instruction (.storageDead 5))
  | "StorageLive(_8);" => some (.instruction (.storageLive 8))
  | "StorageLive(_9);" => some (.instruction (.storageLive 9))
  | "_9 = copy (_1.3: u32);" => some (.instruction (.field 9 1 3))
  | "_8 = copy _9 as u64 (IntToInt);" => some (.instruction (.cast 8 (.reg 9) 64))
  | "StorageDead(_9);" => some (.instruction (.storageDead 9))
  | "_10 = AddWithOverflow(copy _4, copy _8);" => some (.instruction (.overflow 10 .add 64 (.reg 4) (.reg 8)))
  | "assert(!move (_10.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _4, move _8) -> [success: bb2, unwind continue];" => some (.terminator (.assertNoOverflow 10 2))
  | "bb2: {" => some (.start 2)
  | "_3 = move (_10.0: u64);" => some (.instruction (.pairWord 3 10))
  | "StorageDead(_8);" => some (.instruction (.storageDead 8))
  | "StorageDead(_4);" => some (.instruction (.storageDead 4))
  | "StorageLive(_11);" => some (.instruction (.storageLive 11))
  | "_11 = copy (_1.2: u64);" => some (.instruction (.field 11 1 2))
  | "StorageLive(_12);" => some (.instruction (.storageLive 12))
  | "_12 = copy (_1.4: u64);" => some (.instruction (.field 12 1 4))
  | "_0 = [move _2, move _3, move _11, move _12];" => some (.instruction (.resultFields false [2,3,11,12]))
  | "StorageDead(_12);" => some (.instruction (.storageDead 12))
  | "StorageDead(_11);" => some (.instruction (.storageDead 11))
  | "StorageDead(_3);" => some (.instruction (.storageDead 3))
  | "StorageDead(_2);" => some (.instruction (.storageDead 2))
  | "return;" => some (.terminator (.ret))
  | "}" => some (.close)
  | _ => none

def encodeGraph : Program :=
  [(0, ⟨[.storageLive 2, .field 2 1 0, .storageLive 3, .storageLive 4, .storageLive 5, .storageLive 6, .field 6 1 1, .cast 5 (.reg 6) 64, .storageDead 6, .overflow 7 .mul 64 (.reg 5) (.lit (2^32))], .assertNoOverflow 7 1⟩),
   (1, ⟨[.pairWord 4 7, .storageDead 5, .storageLive 8, .storageLive 9, .field 9 1 3, .cast 8 (.reg 9) 64, .storageDead 9, .overflow 10 .add 64 (.reg 4) (.reg 8)], .assertNoOverflow 10 2⟩),
   (2, ⟨[.pairWord 3 10, .storageDead 8, .storageDead 4, .storageLive 11, .field 11 1 2, .storageLive 12, .field 12 1 4, .resultFields false [2,3,11,12], .storageDead 12, .storageDead 11, .storageDead 3, .storageDead 2], .ret⟩)]

def decodeHeader : List String := ["fn decode_address(_1: [u64; 4]) -> DrawAddress {", "debug words => _1;", "let mut _0: DrawAddress;", "let mut _2: u64;", "let mut _3: u32;", "let mut _4: u64;", "let mut _5: u64;", "let mut _6: u64;", "let mut _7: u32;", "let mut _8: u64;", "let mut _9: u64;"]

def decodeToken : String → Option Token
  | "bb0: {" => some (.start 0)
  | "StorageLive(_2);" => some (.instruction (.storageLive 2))
  | "_2 = copy _1[0 of 1];" => some (.instruction (.field 2 1 0))
  | "StorageLive(_3);" => some (.instruction (.storageLive 3))
  | "StorageLive(_4);" => some (.instruction (.storageLive 4))
  | "_5 = copy _1[1 of 2];" => some (.instruction (.field 5 1 1))
  | "_4 = Div(copy _5, const 4294967296_u64);" => some (.instruction (.arithmetic 4 .div 64 (.reg 5) (.lit (2^32))))
  | "_3 = move _4 as u32 (IntToInt);" => some (.instruction (.cast 3 (.reg 4) 32))
  | "StorageDead(_4);" => some (.instruction (.storageDead 4))
  | "StorageLive(_6);" => some (.instruction (.storageLive 6))
  | "_6 = copy _1[2 of 3];" => some (.instruction (.field 6 1 2))
  | "StorageLive(_7);" => some (.instruction (.storageLive 7))
  | "StorageLive(_8);" => some (.instruction (.storageLive 8))
  | "_8 = Rem(copy _5, const 4294967296_u64);" => some (.instruction (.arithmetic 8 .rem 64 (.reg 5) (.lit (2^32))))
  | "_7 = move _8 as u32 (IntToInt);" => some (.instruction (.cast 7 (.reg 8) 32))
  | "StorageDead(_8);" => some (.instruction (.storageDead 8))
  | "StorageLive(_9);" => some (.instruction (.storageLive 9))
  | "_9 = copy _1[3 of 4];" => some (.instruction (.field 9 1 3))
  | "_0 = DrawAddress { run: move _2, chain: move _3, transition: move _6, purpose: move _7, draw: move _9 };" => some (.instruction (.resultFields true [2,3,6,7,9]))
  | "StorageDead(_9);" => some (.instruction (.storageDead 9))
  | "StorageDead(_7);" => some (.instruction (.storageDead 7))
  | "StorageDead(_6);" => some (.instruction (.storageDead 6))
  | "StorageDead(_3);" => some (.instruction (.storageDead 3))
  | "StorageDead(_2);" => some (.instruction (.storageDead 2))
  | "return;" => some (.terminator (.ret))
  | "}" => some (.close)
  | _ => none

def decodeGraph : Program :=
  [(0, ⟨[.storageLive 2, .field 2 1 0, .storageLive 3, .storageLive 4, .field 5 1 1, .arithmetic 4 .div 64 (.reg 5) (.lit (2^32)), .cast 3 (.reg 4) 32, .storageDead 4, .storageLive 6, .field 6 1 2, .storageLive 7, .storageLive 8, .arithmetic 8 .rem 64 (.reg 5) (.lit (2^32)), .cast 7 (.reg 8) 32, .storageDead 8, .storageLive 9, .field 9 1 3, .resultFields true [2,3,6,7,9], .storageDead 9, .storageDead 7, .storageDead 6, .storageDead 3, .storageDead 2], .ret⟩)]

def header : Kind → List String
  | .rank => rankHeader
  | .encode => encodeHeader
  | .decode => decodeHeader

def token : Kind → String → Option Token
  | .rank => rankToken
  | .encode => encodeToken
  | .decode => decodeToken

def graph : Kind → Program
  | .rank => rankGraph
  | .encode => encodeGraph
  | .decode => decodeGraph

def blockCount : Kind → Nat
  | .rank => 9
  | .encode => 3
  | .decode => 1

def decodeProgramLines (k : Kind) (lines : List String) : Option Program := do
  if lines.take (header k).length != header k then none else
    let ts ← (lines.drop (header k).length).mapM (token k)
    blocks (blockCount k) ts

def checkedLines (k : Kind) (lines : List String) : Option Program := do
  let p ← decodeProgramLines k lines
  if p = graph k then some p else none

def checked (k : Kind) (text : String) : Option Program := checkedLines k (tokenize text)

def runLines (k : Kind) (lines : List String) (s : State) : Option Result :=
  (checkedLines k lines).bind (fun p => run p s)

def runText (k : Kind) (text : String) (s : State) : Option Result :=
  (checked k text).bind (fun p => run p s)

theorem accepted_graph (k : Kind) (lines : List String) (p : Program)
    (h : checkedLines k lines = some p) : p = graph k := by
  unfold checkedLines at h
  cases hd : decodeProgramLines k lines with
  | none => simp [hd] at h
  | some q =>
    by_cases he : q = graph k
    · simpa [hd,he] using h.symm
    · simp [hd,he] at h

theorem accepted_lines_execution (k : Kind) (lines : List String) (p : Program) (s : State)
    (h : checkedLines k lines = some p) : runLines k lines s = run (graph k) s := by
  simp [runLines,h,accepted_graph k lines p h]

theorem accepted_text_execution (k : Kind) (text : String) (p : Program) (s : State)
    (h : checked k text = some p) : runText k text s = run (graph k) s :=
  accepted_lines_execution k (tokenize text) p s h

theorem rejected_text (k : Kind) (text : String) (s : State)
    (h : checked k text = none) : runText k text s = none := by simp [runText,h]

end AxiomInfer.L4Campaign.Round99

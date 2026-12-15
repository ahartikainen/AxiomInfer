import AxiomInferRound99.Contracts

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
namespace AxiomInfer.L4Campaign.Round99

def rankText : String := "fn bounded_rank(_1: u128, _2: u64) -> RankResult {\n    debug bound => _1;\n    debug word => _2;\n    let mut _0: RankResult;\n    let mut _3: bool;\n    let _4: u128;\n    let mut _6: u128;\n    let mut _7: (u128, bool);\n    let mut _8: bool;\n    let mut _9: u64;\n    let mut _10: u128;\n    scope 1 {\n        debug w => _4;\n        let _5: u128;\n        scope 2 {\n            debug cutoff => _5;\n        }\n    }\n    scope 3 (inlined convert::num::<impl From<u64> for u128>::from) {\n    }\n\n    bb0: {\n        switchInt(copy _1) -> [0: bb2, otherwise: bb1];\n    }\n\n    bb1: {\n        StorageLive(_3);\n        _3 = Gt(copy _1, const 18446744073709551616_u128);\n        switchInt(move _3) -> [0: bb3, otherwise: bb2];\n    }\n\n    bb2: {\n        _0 = const RankResult::InvalidBound;\n        StorageDead(_3);\n        goto -> bb8;\n    }\n\n    bb3: {\n        StorageDead(_3);\n        StorageLive(_4);\n        _4 = copy _2 as u128 (IntToInt);\n        StorageLive(_5);\n        StorageLive(_6);\n        _6 = Div(const 18446744073709551616_u128, copy _1);\n        _7 = MulWithOverflow(copy _6, copy _1);\n        assert(!move (_7.1: bool), \"attempt to compute `{} * {}`, which would overflow\", move _6, copy _1) -> [success: bb4, unwind continue];\n    }\n\n    bb4: {\n        _5 = move (_7.0: u128);\n        StorageDead(_6);\n        StorageLive(_8);\n        _8 = Ge(copy _4, copy _5);\n        switchInt(move _8) -> [0: bb6, otherwise: bb5];\n    }\n\n    bb5: {\n        _0 = const RankResult::Retry;\n        goto -> bb7;\n    }\n\n    bb6: {\n        StorageLive(_9);\n        StorageLive(_10);\n        _10 = Rem(copy _4, copy _1);\n        _9 = move _10 as u64 (IntToInt);\n        StorageDead(_10);\n        _0 = RankResult::Rank(move _9);\n        StorageDead(_9);\n        goto -> bb7;\n    }\n\n    bb7: {\n        StorageDead(_8);\n        StorageDead(_5);\n        StorageDead(_4);\n        goto -> bb8;\n    }\n\n    bb8: {\n        return;\n    }\n}"

def rankLines : List String := ["fn bounded_rank(_1: u128, _2: u64) -> RankResult {", "debug bound => _1;", "debug word => _2;", "let mut _0: RankResult;", "let mut _3: bool;", "let _4: u128;", "let mut _6: u128;", "let mut _7: (u128, bool);", "let mut _8: bool;", "let mut _9: u64;", "let mut _10: u128;", "scope 1 {", "debug w => _4;", "let _5: u128;", "scope 2 {", "debug cutoff => _5;", "}", "}", "scope 3 (inlined convert::num::<impl From<u64> for u128>::from) {", "}", "bb0: {", "switchInt(copy _1) -> [0: bb2, otherwise: bb1];", "}", "bb1: {", "StorageLive(_3);", "_3 = Gt(copy _1, const 18446744073709551616_u128);", "switchInt(move _3) -> [0: bb3, otherwise: bb2];", "}", "bb2: {", "_0 = const RankResult::InvalidBound;", "StorageDead(_3);", "goto -> bb8;", "}", "bb3: {", "StorageDead(_3);", "StorageLive(_4);", "_4 = copy _2 as u128 (IntToInt);", "StorageLive(_5);", "StorageLive(_6);", "_6 = Div(const 18446744073709551616_u128, copy _1);", "_7 = MulWithOverflow(copy _6, copy _1);", "assert(!move (_7.1: bool), \"attempt to compute `{} * {}`, which would overflow\", move _6, copy _1) -> [success: bb4, unwind continue];", "}", "bb4: {", "_5 = move (_7.0: u128);", "StorageDead(_6);", "StorageLive(_8);", "_8 = Ge(copy _4, copy _5);", "switchInt(move _8) -> [0: bb6, otherwise: bb5];", "}", "bb5: {", "_0 = const RankResult::Retry;", "goto -> bb7;", "}", "bb6: {", "StorageLive(_9);", "StorageLive(_10);", "_10 = Rem(copy _4, copy _1);", "_9 = move _10 as u64 (IntToInt);", "StorageDead(_10);", "_0 = RankResult::Rank(move _9);", "StorageDead(_9);", "goto -> bb7;", "}", "bb7: {", "StorageDead(_8);", "StorageDead(_5);", "StorageDead(_4);", "goto -> bb8;", "}", "bb8: {", "return;", "}", "}"]

theorem rank_decoded : checkedLines .rank rankLines = some (graph .rank) := by decide

theorem rank_lines_execute (s : State) : runLines .rank rankLines s = run (graph .rank) s :=
  accepted_lines_execution .rank rankLines (graph .rank) s rank_decoded

theorem rank_text_executes (s : State) (h : tokenize rankText = rankLines) :
    runText .rank rankText s = run (graph .rank) s := by
  apply accepted_text_execution .rank rankText (graph .rank) s
  simpa [checked,h] using rank_decoded

def encodeText : String := "fn encode_address(_1: DrawAddress) -> [u64; 4] {\n    debug a => _1;\n    let mut _0: [u64; 4];\n    let mut _2: u64;\n    let mut _3: u64;\n    let mut _4: u64;\n    let mut _5: u64;\n    let mut _6: u32;\n    let mut _7: (u64, bool);\n    let mut _8: u64;\n    let mut _9: u32;\n    let mut _10: (u64, bool);\n    let mut _11: u64;\n    let mut _12: u64;\n    scope 1 (inlined convert::num::<impl From<u32> for u64>::from) {\n    }\n    scope 2 (inlined convert::num::<impl From<u32> for u64>::from) {\n    }\n\n    bb0: {\n        StorageLive(_2);\n        _2 = copy (_1.0: u64);\n        StorageLive(_3);\n        StorageLive(_4);\n        StorageLive(_5);\n        StorageLive(_6);\n        _6 = copy (_1.1: u32);\n        _5 = copy _6 as u64 (IntToInt);\n        StorageDead(_6);\n        _7 = MulWithOverflow(copy _5, const 4294967296_u64);\n        assert(!move (_7.1: bool), \"attempt to compute `{} * {}`, which would overflow\", move _5, const 4294967296_u64) -> [success: bb1, unwind continue];\n    }\n\n    bb1: {\n        _4 = move (_7.0: u64);\n        StorageDead(_5);\n        StorageLive(_8);\n        StorageLive(_9);\n        _9 = copy (_1.3: u32);\n        _8 = copy _9 as u64 (IntToInt);\n        StorageDead(_9);\n        _10 = AddWithOverflow(copy _4, copy _8);\n        assert(!move (_10.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _4, move _8) -> [success: bb2, unwind continue];\n    }\n\n    bb2: {\n        _3 = move (_10.0: u64);\n        StorageDead(_8);\n        StorageDead(_4);\n        StorageLive(_11);\n        _11 = copy (_1.2: u64);\n        StorageLive(_12);\n        _12 = copy (_1.4: u64);\n        _0 = [move _2, move _3, move _11, move _12];\n        StorageDead(_12);\n        StorageDead(_11);\n        StorageDead(_3);\n        StorageDead(_2);\n        return;\n    }\n}"

def encodeLines : List String := ["fn encode_address(_1: DrawAddress) -> [u64; 4] {", "debug a => _1;", "let mut _0: [u64; 4];", "let mut _2: u64;", "let mut _3: u64;", "let mut _4: u64;", "let mut _5: u64;", "let mut _6: u32;", "let mut _7: (u64, bool);", "let mut _8: u64;", "let mut _9: u32;", "let mut _10: (u64, bool);", "let mut _11: u64;", "let mut _12: u64;", "scope 1 (inlined convert::num::<impl From<u32> for u64>::from) {", "}", "scope 2 (inlined convert::num::<impl From<u32> for u64>::from) {", "}", "bb0: {", "StorageLive(_2);", "_2 = copy (_1.0: u64);", "StorageLive(_3);", "StorageLive(_4);", "StorageLive(_5);", "StorageLive(_6);", "_6 = copy (_1.1: u32);", "_5 = copy _6 as u64 (IntToInt);", "StorageDead(_6);", "_7 = MulWithOverflow(copy _5, const 4294967296_u64);", "assert(!move (_7.1: bool), \"attempt to compute `{} * {}`, which would overflow\", move _5, const 4294967296_u64) -> [success: bb1, unwind continue];", "}", "bb1: {", "_4 = move (_7.0: u64);", "StorageDead(_5);", "StorageLive(_8);", "StorageLive(_9);", "_9 = copy (_1.3: u32);", "_8 = copy _9 as u64 (IntToInt);", "StorageDead(_9);", "_10 = AddWithOverflow(copy _4, copy _8);", "assert(!move (_10.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _4, move _8) -> [success: bb2, unwind continue];", "}", "bb2: {", "_3 = move (_10.0: u64);", "StorageDead(_8);", "StorageDead(_4);", "StorageLive(_11);", "_11 = copy (_1.2: u64);", "StorageLive(_12);", "_12 = copy (_1.4: u64);", "_0 = [move _2, move _3, move _11, move _12];", "StorageDead(_12);", "StorageDead(_11);", "StorageDead(_3);", "StorageDead(_2);", "return;", "}", "}"]

theorem encode_decoded : checkedLines .encode encodeLines = some (graph .encode) := by decide

theorem encode_lines_execute (s : State) : runLines .encode encodeLines s = run (graph .encode) s :=
  accepted_lines_execution .encode encodeLines (graph .encode) s encode_decoded

theorem encode_text_executes (s : State) (h : tokenize encodeText = encodeLines) :
    runText .encode encodeText s = run (graph .encode) s := by
  apply accepted_text_execution .encode encodeText (graph .encode) s
  simpa [checked,h] using encode_decoded

def decodeText : String := "fn decode_address(_1: [u64; 4]) -> DrawAddress {\n    debug words => _1;\n    let mut _0: DrawAddress;\n    let mut _2: u64;\n    let mut _3: u32;\n    let mut _4: u64;\n    let mut _5: u64;\n    let mut _6: u64;\n    let mut _7: u32;\n    let mut _8: u64;\n    let mut _9: u64;\n\n    bb0: {\n        StorageLive(_2);\n        _2 = copy _1[0 of 1];\n        StorageLive(_3);\n        StorageLive(_4);\n        _5 = copy _1[1 of 2];\n        _4 = Div(copy _5, const 4294967296_u64);\n        _3 = move _4 as u32 (IntToInt);\n        StorageDead(_4);\n        StorageLive(_6);\n        _6 = copy _1[2 of 3];\n        StorageLive(_7);\n        StorageLive(_8);\n        _8 = Rem(copy _5, const 4294967296_u64);\n        _7 = move _8 as u32 (IntToInt);\n        StorageDead(_8);\n        StorageLive(_9);\n        _9 = copy _1[3 of 4];\n        _0 = DrawAddress { run: move _2, chain: move _3, transition: move _6, purpose: move _7, draw: move _9 };\n        StorageDead(_9);\n        StorageDead(_7);\n        StorageDead(_6);\n        StorageDead(_3);\n        StorageDead(_2);\n        return;\n    }\n}"

def decodeLines : List String := ["fn decode_address(_1: [u64; 4]) -> DrawAddress {", "debug words => _1;", "let mut _0: DrawAddress;", "let mut _2: u64;", "let mut _3: u32;", "let mut _4: u64;", "let mut _5: u64;", "let mut _6: u64;", "let mut _7: u32;", "let mut _8: u64;", "let mut _9: u64;", "bb0: {", "StorageLive(_2);", "_2 = copy _1[0 of 1];", "StorageLive(_3);", "StorageLive(_4);", "_5 = copy _1[1 of 2];", "_4 = Div(copy _5, const 4294967296_u64);", "_3 = move _4 as u32 (IntToInt);", "StorageDead(_4);", "StorageLive(_6);", "_6 = copy _1[2 of 3];", "StorageLive(_7);", "StorageLive(_8);", "_8 = Rem(copy _5, const 4294967296_u64);", "_7 = move _8 as u32 (IntToInt);", "StorageDead(_8);", "StorageLive(_9);", "_9 = copy _1[3 of 4];", "_0 = DrawAddress { run: move _2, chain: move _3, transition: move _6, purpose: move _7, draw: move _9 };", "StorageDead(_9);", "StorageDead(_7);", "StorageDead(_6);", "StorageDead(_3);", "StorageDead(_2);", "return;", "}", "}"]

theorem decode_decoded : checkedLines .decode decodeLines = some (graph .decode) := by decide

theorem decode_lines_execute (s : State) : runLines .decode decodeLines s = run (graph .decode) s :=
  accepted_lines_execution .decode decodeLines (graph .decode) s decode_decoded

theorem decode_text_executes (s : State) (h : tokenize decodeText = decodeLines) :
    runText .decode decodeText s = run (graph .decode) s := by
  apply accepted_text_execution .decode decodeText (graph .decode) s
  simpa [checked,h] using decode_decoded

theorem rank_lines_refine (b w : Nat) (hw : w < 2^64) :
    runLines .rank rankLines (rankInput b w) = some (rankReference b w) :=
  (rank_lines_execute (rankInput b w)).trans (rank_graph_exec b w hw)

theorem rank_text_refines (b w : Nat) (hw : w < 2^64) (h : tokenize rankText = rankLines) :
    runText .rank rankText (rankInput b w) = some (rankReference b w) :=
  (rank_text_executes (rankInput b w) h).trans (rank_graph_exec b w hw)

theorem encode_lines_refine (r c t p d : Nat) (hc : c < 2^32) (hp : p < 2^32) :
    runLines .encode encodeLines (fieldInput [r,c,t,p,d]) = some (.encoded [r,packed c p,t,d]) :=
  (encode_lines_execute (fieldInput [r,c,t,p,d])).trans (encode_graph_exec r c t p d hc hp)

theorem encode_text_refines (r c t p d : Nat) (hc : c < 2^32) (hp : p < 2^32) (h : tokenize encodeText = encodeLines) :
    runText .encode encodeText (fieldInput [r,c,t,p,d]) = some (.encoded [r,packed c p,t,d]) :=
  (encode_text_executes (fieldInput [r,c,t,p,d]) h).trans (encode_graph_exec r c t p d hc hp)

theorem decode_lines_refine (r x t d : Nat) (hx : x < 2^64) :
    runLines .decode decodeLines (fieldInput [r,x,t,d]) = some (.address [r,x/2^32,t,x%2^32,d]) :=
  (decode_lines_execute (fieldInput [r,x,t,d])).trans (decode_graph_exec r x t d hx)

theorem decode_text_refines (r x t d : Nat) (hx : x < 2^64) (h : tokenize decodeText = decodeLines) :
    runText .decode decodeText (fieldInput [r,x,t,d]) = some (.address [r,x/2^32,t,x%2^32,d]) :=
  (decode_text_executes (fieldInput [r,x,t,d]) h).trans (decode_graph_exec r x t d hx)

end AxiomInfer.L4Campaign.Round99

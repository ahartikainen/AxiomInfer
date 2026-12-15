import AxiomInferRound98.CheckedMir

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace AxiomInfer.L4Campaign.Round98

def addText : String := "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}"

def addLines : List String := ["fn add64(_1: i64, _2: i64) -> Option<i64> {", "debug a => _1;", "debug b => _2;", "let mut _0: std::option::Option<i64>;", "scope 1 (inlined core::num::<impl i64>::checked_add) {", "let _3: i64;", "let _4: bool;", "let mut _5: (i64, bool);", "scope 2 {", "scope 5 (inlined std::intrinsics::unlikely) {", "let _6: ();", "}", "}", "scope 3 (inlined core::num::<impl i64>::overflowing_add) {", "scope 4 {", "}", "}", "}", "bb0: {", "StorageLive(_5);", "_5 = AddWithOverflow(copy _1, copy _2);", "StorageLive(_3);", "_3 = copy (_5.0: i64);", "StorageLive(_4);", "_4 = copy (_5.1: bool);", "StorageDead(_5);", "switchInt(copy _4) -> [0: bb4, otherwise: bb2];", "}", "bb1: {", "StorageDead(_4);", "StorageDead(_3);", "return;", "}", "bb2: {", "_6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];", "}", "bb3: {", "_0 = const Option::<i64>::None;", "goto -> bb1;", "}", "bb4: {", "_0 = Option::<i64>::Some(copy _3);", "goto -> bb1;", "}", "}"]

theorem add_decoded : checkedLines .add addLines = some (graph .add) := by decide

theorem add_lines_refine (a b : Int64) : runLines .add addLines a b = some (reference .add a b) :=
  accepted_lines_execution .add addLines (graph .add) a b add_decoded

theorem add_text_refines (a b : Int64) (h : tokenize addText = addLines) :
    runText .add addText a b = some (reference .add a b) := by
  apply accepted_text_execution .add addText (graph .add) a b
  simpa [checked, h] using add_decoded

def subText : String := "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}"

def subLines : List String := ["fn sub64(_1: i64, _2: i64) -> Option<i64> {", "debug a => _1;", "debug b => _2;", "let mut _0: std::option::Option<i64>;", "scope 1 (inlined core::num::<impl i64>::checked_sub) {", "let _3: i64;", "let _4: bool;", "let mut _5: (i64, bool);", "scope 2 {", "scope 5 (inlined std::intrinsics::unlikely) {", "let _6: ();", "}", "}", "scope 3 (inlined core::num::<impl i64>::overflowing_sub) {", "scope 4 {", "}", "}", "}", "bb0: {", "StorageLive(_5);", "_5 = SubWithOverflow(copy _1, copy _2);", "StorageLive(_3);", "_3 = copy (_5.0: i64);", "StorageLive(_4);", "_4 = copy (_5.1: bool);", "StorageDead(_5);", "switchInt(copy _4) -> [0: bb4, otherwise: bb2];", "}", "bb1: {", "StorageDead(_4);", "StorageDead(_3);", "return;", "}", "bb2: {", "_6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];", "}", "bb3: {", "_0 = const Option::<i64>::None;", "goto -> bb1;", "}", "bb4: {", "_0 = Option::<i64>::Some(copy _3);", "goto -> bb1;", "}", "}"]

theorem sub_decoded : checkedLines .sub subLines = some (graph .sub) := by decide

theorem sub_lines_refine (a b : Int64) : runLines .sub subLines a b = some (reference .sub a b) :=
  accepted_lines_execution .sub subLines (graph .sub) a b sub_decoded

theorem sub_text_refines (a b : Int64) (h : tokenize subText = subLines) :
    runText .sub subText a b = some (reference .sub a b) := by
  apply accepted_text_execution .sub subText (graph .sub) a b
  simpa [checked, h] using sub_decoded

def mulText : String := "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}"

def mulLines : List String := ["fn mul64(_1: i64, _2: i64) -> Option<i64> {", "debug a => _1;", "debug b => _2;", "let mut _0: std::option::Option<i64>;", "scope 1 (inlined core::num::<impl i64>::checked_mul) {", "let _3: i64;", "let _4: bool;", "let mut _5: (i64, bool);", "scope 2 {", "scope 5 (inlined std::intrinsics::unlikely) {", "let _6: ();", "}", "}", "scope 3 (inlined core::num::<impl i64>::overflowing_mul) {", "scope 4 {", "}", "}", "}", "bb0: {", "StorageLive(_5);", "_5 = MulWithOverflow(copy _1, copy _2);", "StorageLive(_3);", "_3 = copy (_5.0: i64);", "StorageLive(_4);", "_4 = copy (_5.1: bool);", "StorageDead(_5);", "switchInt(copy _4) -> [0: bb4, otherwise: bb2];", "}", "bb1: {", "StorageDead(_4);", "StorageDead(_3);", "return;", "}", "bb2: {", "_6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];", "}", "bb3: {", "_0 = const Option::<i64>::None;", "goto -> bb1;", "}", "bb4: {", "_0 = Option::<i64>::Some(copy _3);", "goto -> bb1;", "}", "}"]

theorem mul_decoded : checkedLines .mul mulLines = some (graph .mul) := by decide

theorem mul_lines_refine (a b : Int64) : runLines .mul mulLines a b = some (reference .mul a b) :=
  accepted_lines_execution .mul mulLines (graph .mul) a b mul_decoded

theorem mul_text_refines (a b : Int64) (h : tokenize mulText = mulLines) :
    runText .mul mulText a b = some (reference .mul a b) := by
  apply accepted_text_execution .mul mulText (graph .mul) a b
  simpa [checked, h] using mul_decoded

end AxiomInfer.L4Campaign.Round98

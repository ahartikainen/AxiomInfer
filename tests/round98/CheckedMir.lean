import AxiomInferRound98.Bodies

namespace AxiomInfer.L4Campaign.Round98

-- mir98-0001: raw_normalization
#guard tokenize addText == addLines
-- mir98-0002: raw_graph_decode
#guard checked .add addText == some (graph .add)
-- mir98-0003: reject_argument_type
#guard (checked .add "fn add64(_1: u64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0004: reject_overflow_opcode
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0005: reject_operand_order
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _2, copy _1);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0006: reject_wrong_projection
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.1: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0007: reject_missing_storage_live
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        \n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0008: reject_early_storage_dead
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageDead(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0009: reject_swapped_branch
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb2, otherwise: bb4];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0010: reject_wrong_cold_target
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb4, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0011: reject_wrong_return
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0012: reject_wrong_jump
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb0;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0013: reject_duplicate_block
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb2: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0014: reject_unknown_instruction
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        nop;\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0015: reject_trailing_text
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}\nunreachable;").isNone
-- mir98-0016: reject_truncation
#guard (checked .add "fn add64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n").isNone
-- mir98-0017: layout
#guard checked .add "\nfn add64(_1: i64, _2: i64) -> Option<i64> {\r\n    debug a => _1;\r\n    debug b => _2;\r\n    let mut _0: std::option::Option<i64>;\r\n    scope 1 (inlined core::num::<impl i64>::checked_add) {\r\n        let _3: i64;\r\n        let _4: bool;\r\n        let mut _5: (i64, bool);\r\n        scope 2 {\r\n            scope 5 (inlined std::intrinsics::unlikely) {\r\n                let _6: ();\r\n            }\r\n        }\r\n        scope 3 (inlined core::num::<impl i64>::overflowing_add) {\r\n            scope 4 {\r\n            }\r\n        }\r\n    }\r\n\r\n    bb0: {\r\n        StorageLive(_5);\r\n        _5 = AddWithOverflow(copy _1, copy _2);\r\n        StorageLive(_3);\r\n        _3 = copy (_5.0: i64);\r\n        StorageLive(_4);\r\n        _4 = copy (_5.1: bool);\r\n        StorageDead(_5);\r\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\r\n    }\r\n\r\n    bb1: {\r\n        StorageDead(_4);\r\n        StorageDead(_3);\r\n        return;\r\n    }\r\n\r\n    bb2: {\r\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\r\n    }\r\n\r\n    bb3: {\r\n        _0 = const Option::<i64>::None;\r\n        goto -> bb1;\r\n    }\r\n\r\n    bb4: {\r\n        _0 = Option::<i64>::Some(copy _3);\r\n        goto -> bb1;\r\n    }\r\n}\n" == some (graph .add)
-- mir98-0018: raw_normalization
#guard tokenize subText == subLines
-- mir98-0019: raw_graph_decode
#guard checked .sub subText == some (graph .sub)
-- mir98-0020: reject_argument_type
#guard (checked .sub "fn sub64(_1: u64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0021: reject_overflow_opcode
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0022: reject_operand_order
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _2, copy _1);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0023: reject_wrong_projection
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.1: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0024: reject_missing_storage_live
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        \n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0025: reject_early_storage_dead
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageDead(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0026: reject_swapped_branch
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb2, otherwise: bb4];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0027: reject_wrong_cold_target
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb4, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0028: reject_wrong_return
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0029: reject_wrong_jump
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb0;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0030: reject_duplicate_block
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb2: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0031: reject_unknown_instruction
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        nop;\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0032: reject_trailing_text
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}\nunreachable;").isNone
-- mir98-0033: reject_truncation
#guard (checked .sub "fn sub64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = SubWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n").isNone
-- mir98-0034: layout
#guard checked .sub "\nfn sub64(_1: i64, _2: i64) -> Option<i64> {\r\n    debug a => _1;\r\n    debug b => _2;\r\n    let mut _0: std::option::Option<i64>;\r\n    scope 1 (inlined core::num::<impl i64>::checked_sub) {\r\n        let _3: i64;\r\n        let _4: bool;\r\n        let mut _5: (i64, bool);\r\n        scope 2 {\r\n            scope 5 (inlined std::intrinsics::unlikely) {\r\n                let _6: ();\r\n            }\r\n        }\r\n        scope 3 (inlined core::num::<impl i64>::overflowing_sub) {\r\n            scope 4 {\r\n            }\r\n        }\r\n    }\r\n\r\n    bb0: {\r\n        StorageLive(_5);\r\n        _5 = SubWithOverflow(copy _1, copy _2);\r\n        StorageLive(_3);\r\n        _3 = copy (_5.0: i64);\r\n        StorageLive(_4);\r\n        _4 = copy (_5.1: bool);\r\n        StorageDead(_5);\r\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\r\n    }\r\n\r\n    bb1: {\r\n        StorageDead(_4);\r\n        StorageDead(_3);\r\n        return;\r\n    }\r\n\r\n    bb2: {\r\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\r\n    }\r\n\r\n    bb3: {\r\n        _0 = const Option::<i64>::None;\r\n        goto -> bb1;\r\n    }\r\n\r\n    bb4: {\r\n        _0 = Option::<i64>::Some(copy _3);\r\n        goto -> bb1;\r\n    }\r\n}\n" == some (graph .sub)
-- mir98-0035: raw_normalization
#guard tokenize mulText == mulLines
-- mir98-0036: raw_graph_decode
#guard checked .mul mulText == some (graph .mul)
-- mir98-0037: reject_argument_type
#guard (checked .mul "fn mul64(_1: u64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0038: reject_overflow_opcode
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = AddWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0039: reject_operand_order
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _2, copy _1);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0040: reject_wrong_projection
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.1: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0041: reject_missing_storage_live
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        \n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0042: reject_early_storage_dead
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageDead(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0043: reject_swapped_branch
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb2, otherwise: bb4];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0044: reject_wrong_cold_target
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb4, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0045: reject_wrong_return
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0046: reject_wrong_jump
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb0;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0047: reject_duplicate_block
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb2: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0048: reject_unknown_instruction
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        nop;\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}").isNone
-- mir98-0049: reject_trailing_text
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n}\nunreachable;").isNone
-- mir98-0050: reject_truncation
#guard (checked .mul "fn mul64(_1: i64, _2: i64) -> Option<i64> {\n    debug a => _1;\n    debug b => _2;\n    let mut _0: std::option::Option<i64>;\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\n        let _3: i64;\n        let _4: bool;\n        let mut _5: (i64, bool);\n        scope 2 {\n            scope 5 (inlined std::intrinsics::unlikely) {\n                let _6: ();\n            }\n        }\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\n            scope 4 {\n            }\n        }\n    }\n\n    bb0: {\n        StorageLive(_5);\n        _5 = MulWithOverflow(copy _1, copy _2);\n        StorageLive(_3);\n        _3 = copy (_5.0: i64);\n        StorageLive(_4);\n        _4 = copy (_5.1: bool);\n        StorageDead(_5);\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\n    }\n\n    bb1: {\n        StorageDead(_4);\n        StorageDead(_3);\n        return;\n    }\n\n    bb2: {\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\n    }\n\n    bb3: {\n        _0 = const Option::<i64>::None;\n        goto -> bb1;\n    }\n\n    bb4: {\n        _0 = Option::<i64>::Some(copy _3);\n        goto -> bb1;\n    }\n").isNone
-- mir98-0051: layout
#guard checked .mul "\nfn mul64(_1: i64, _2: i64) -> Option<i64> {\r\n    debug a => _1;\r\n    debug b => _2;\r\n    let mut _0: std::option::Option<i64>;\r\n    scope 1 (inlined core::num::<impl i64>::checked_mul) {\r\n        let _3: i64;\r\n        let _4: bool;\r\n        let mut _5: (i64, bool);\r\n        scope 2 {\r\n            scope 5 (inlined std::intrinsics::unlikely) {\r\n                let _6: ();\r\n            }\r\n        }\r\n        scope 3 (inlined core::num::<impl i64>::overflowing_mul) {\r\n            scope 4 {\r\n            }\r\n        }\r\n    }\r\n\r\n    bb0: {\r\n        StorageLive(_5);\r\n        _5 = MulWithOverflow(copy _1, copy _2);\r\n        StorageLive(_3);\r\n        _3 = copy (_5.0: i64);\r\n        StorageLive(_4);\r\n        _4 = copy (_5.1: bool);\r\n        StorageDead(_5);\r\n        switchInt(copy _4) -> [0: bb4, otherwise: bb2];\r\n    }\r\n\r\n    bb1: {\r\n        StorageDead(_4);\r\n        StorageDead(_3);\r\n        return;\r\n    }\r\n\r\n    bb2: {\r\n        _6 = std::intrinsics::cold_path() -> [return: bb3, unwind unreachable];\r\n    }\r\n\r\n    bb3: {\r\n        _0 = const Option::<i64>::None;\r\n        goto -> bb1;\r\n    }\r\n\r\n    bb4: {\r\n        _0 = Option::<i64>::Some(copy _3);\r\n        goto -> bb1;\r\n    }\r\n}\n" == some (graph .mul)
-- mir98-0052: add64
#guard runText .add addText (-9223372036854775808) (-9223372036854775808) == some (none)
-- mir98-0053: add64
#guard runText .add addText (-9223372036854775808) (-9223372036854775807) == some (none)
-- mir98-0054: add64
#guard runText .add addText (-9223372036854775808) (-2) == some (none)
-- mir98-0055: add64
#guard runText .add addText (-9223372036854775808) (-1) == some (none)
-- mir98-0056: add64
#guard runText .add addText (-9223372036854775808) (0) == some (some (-9223372036854775808))
-- mir98-0057: add64
#guard runText .add addText (-9223372036854775808) (1) == some (some (-9223372036854775807))
-- mir98-0058: add64
#guard runText .add addText (-9223372036854775808) (2) == some (some (-9223372036854775806))
-- mir98-0059: add64
#guard runText .add addText (-9223372036854775808) (9223372036854775806) == some (some (-2))
-- mir98-0060: add64
#guard runText .add addText (-9223372036854775808) (9223372036854775807) == some (some (-1))
-- mir98-0061: add64
#guard runText .add addText (-9223372036854775807) (-9223372036854775808) == some (none)
-- mir98-0062: add64
#guard runText .add addText (-9223372036854775807) (-9223372036854775807) == some (none)
-- mir98-0063: add64
#guard runText .add addText (-9223372036854775807) (-2) == some (none)
-- mir98-0064: add64
#guard runText .add addText (-9223372036854775807) (-1) == some (some (-9223372036854775808))
-- mir98-0065: add64
#guard runText .add addText (-9223372036854775807) (0) == some (some (-9223372036854775807))
-- mir98-0066: add64
#guard runText .add addText (-9223372036854775807) (1) == some (some (-9223372036854775806))
-- mir98-0067: add64
#guard runText .add addText (-9223372036854775807) (2) == some (some (-9223372036854775805))
-- mir98-0068: add64
#guard runText .add addText (-9223372036854775807) (9223372036854775806) == some (some (-1))
-- mir98-0069: add64
#guard runText .add addText (-9223372036854775807) (9223372036854775807) == some (some (0))
-- mir98-0070: add64
#guard runText .add addText (-2) (-9223372036854775808) == some (none)
-- mir98-0071: add64
#guard runText .add addText (-2) (-9223372036854775807) == some (none)
-- mir98-0072: add64
#guard runText .add addText (-2) (-2) == some (some (-4))
-- mir98-0073: add64
#guard runText .add addText (-2) (-1) == some (some (-3))
-- mir98-0074: add64
#guard runText .add addText (-2) (0) == some (some (-2))
-- mir98-0075: add64
#guard runText .add addText (-2) (1) == some (some (-1))
-- mir98-0076: add64
#guard runText .add addText (-2) (2) == some (some (0))
-- mir98-0077: add64
#guard runText .add addText (-2) (9223372036854775806) == some (some (9223372036854775804))
-- mir98-0078: add64
#guard runText .add addText (-2) (9223372036854775807) == some (some (9223372036854775805))
-- mir98-0079: add64
#guard runText .add addText (-1) (-9223372036854775808) == some (none)
-- mir98-0080: add64
#guard runText .add addText (-1) (-9223372036854775807) == some (some (-9223372036854775808))
-- mir98-0081: add64
#guard runText .add addText (-1) (-2) == some (some (-3))
-- mir98-0082: add64
#guard runText .add addText (-1) (-1) == some (some (-2))
-- mir98-0083: add64
#guard runText .add addText (-1) (0) == some (some (-1))
-- mir98-0084: add64
#guard runText .add addText (-1) (1) == some (some (0))
-- mir98-0085: add64
#guard runText .add addText (-1) (2) == some (some (1))
-- mir98-0086: add64
#guard runText .add addText (-1) (9223372036854775806) == some (some (9223372036854775805))
-- mir98-0087: add64
#guard runText .add addText (-1) (9223372036854775807) == some (some (9223372036854775806))
-- mir98-0088: add64
#guard runText .add addText (0) (-9223372036854775808) == some (some (-9223372036854775808))
-- mir98-0089: add64
#guard runText .add addText (0) (-9223372036854775807) == some (some (-9223372036854775807))
-- mir98-0090: add64
#guard runText .add addText (0) (-2) == some (some (-2))
-- mir98-0091: add64
#guard runText .add addText (0) (-1) == some (some (-1))
-- mir98-0092: add64
#guard runText .add addText (0) (0) == some (some (0))
-- mir98-0093: add64
#guard runText .add addText (0) (1) == some (some (1))
-- mir98-0094: add64
#guard runText .add addText (0) (2) == some (some (2))
-- mir98-0095: add64
#guard runText .add addText (0) (9223372036854775806) == some (some (9223372036854775806))
-- mir98-0096: add64
#guard runText .add addText (0) (9223372036854775807) == some (some (9223372036854775807))
-- mir98-0097: add64
#guard runText .add addText (1) (-9223372036854775808) == some (some (-9223372036854775807))
-- mir98-0098: add64
#guard runText .add addText (1) (-9223372036854775807) == some (some (-9223372036854775806))
-- mir98-0099: add64
#guard runText .add addText (1) (-2) == some (some (-1))
-- mir98-0100: add64
#guard runText .add addText (1) (-1) == some (some (0))
-- mir98-0101: add64
#guard runText .add addText (1) (0) == some (some (1))
-- mir98-0102: add64
#guard runText .add addText (1) (1) == some (some (2))
-- mir98-0103: add64
#guard runText .add addText (1) (2) == some (some (3))
-- mir98-0104: add64
#guard runText .add addText (1) (9223372036854775806) == some (some (9223372036854775807))
-- mir98-0105: add64
#guard runText .add addText (1) (9223372036854775807) == some (none)
-- mir98-0106: add64
#guard runText .add addText (2) (-9223372036854775808) == some (some (-9223372036854775806))
-- mir98-0107: add64
#guard runText .add addText (2) (-9223372036854775807) == some (some (-9223372036854775805))
-- mir98-0108: add64
#guard runText .add addText (2) (-2) == some (some (0))
-- mir98-0109: add64
#guard runText .add addText (2) (-1) == some (some (1))
-- mir98-0110: add64
#guard runText .add addText (2) (0) == some (some (2))
-- mir98-0111: add64
#guard runText .add addText (2) (1) == some (some (3))
-- mir98-0112: add64
#guard runText .add addText (2) (2) == some (some (4))
-- mir98-0113: add64
#guard runText .add addText (2) (9223372036854775806) == some (none)
-- mir98-0114: add64
#guard runText .add addText (2) (9223372036854775807) == some (none)
-- mir98-0115: add64
#guard runText .add addText (9223372036854775806) (-9223372036854775808) == some (some (-2))
-- mir98-0116: add64
#guard runText .add addText (9223372036854775806) (-9223372036854775807) == some (some (-1))
-- mir98-0117: add64
#guard runText .add addText (9223372036854775806) (-2) == some (some (9223372036854775804))
-- mir98-0118: add64
#guard runText .add addText (9223372036854775806) (-1) == some (some (9223372036854775805))
-- mir98-0119: add64
#guard runText .add addText (9223372036854775806) (0) == some (some (9223372036854775806))
-- mir98-0120: add64
#guard runText .add addText (9223372036854775806) (1) == some (some (9223372036854775807))
-- mir98-0121: add64
#guard runText .add addText (9223372036854775806) (2) == some (none)
-- mir98-0122: add64
#guard runText .add addText (9223372036854775806) (9223372036854775806) == some (none)
-- mir98-0123: add64
#guard runText .add addText (9223372036854775806) (9223372036854775807) == some (none)
-- mir98-0124: add64
#guard runText .add addText (9223372036854775807) (-9223372036854775808) == some (some (-1))
-- mir98-0125: add64
#guard runText .add addText (9223372036854775807) (-9223372036854775807) == some (some (0))
-- mir98-0126: add64
#guard runText .add addText (9223372036854775807) (-2) == some (some (9223372036854775805))
-- mir98-0127: add64
#guard runText .add addText (9223372036854775807) (-1) == some (some (9223372036854775806))
-- mir98-0128: add64
#guard runText .add addText (9223372036854775807) (0) == some (some (9223372036854775807))
-- mir98-0129: add64
#guard runText .add addText (9223372036854775807) (1) == some (none)
-- mir98-0130: add64
#guard runText .add addText (9223372036854775807) (2) == some (none)
-- mir98-0131: add64
#guard runText .add addText (9223372036854775807) (9223372036854775806) == some (none)
-- mir98-0132: add64
#guard runText .add addText (9223372036854775807) (9223372036854775807) == some (none)
-- mir98-0133: sub64
#guard runText .sub subText (-9223372036854775808) (-9223372036854775808) == some (some (0))
-- mir98-0134: sub64
#guard runText .sub subText (-9223372036854775808) (-9223372036854775807) == some (some (-1))
-- mir98-0135: sub64
#guard runText .sub subText (-9223372036854775808) (-2) == some (some (-9223372036854775806))
-- mir98-0136: sub64
#guard runText .sub subText (-9223372036854775808) (-1) == some (some (-9223372036854775807))
-- mir98-0137: sub64
#guard runText .sub subText (-9223372036854775808) (0) == some (some (-9223372036854775808))
-- mir98-0138: sub64
#guard runText .sub subText (-9223372036854775808) (1) == some (none)
-- mir98-0139: sub64
#guard runText .sub subText (-9223372036854775808) (2) == some (none)
-- mir98-0140: sub64
#guard runText .sub subText (-9223372036854775808) (9223372036854775806) == some (none)
-- mir98-0141: sub64
#guard runText .sub subText (-9223372036854775808) (9223372036854775807) == some (none)
-- mir98-0142: sub64
#guard runText .sub subText (-9223372036854775807) (-9223372036854775808) == some (some (1))
-- mir98-0143: sub64
#guard runText .sub subText (-9223372036854775807) (-9223372036854775807) == some (some (0))
-- mir98-0144: sub64
#guard runText .sub subText (-9223372036854775807) (-2) == some (some (-9223372036854775805))
-- mir98-0145: sub64
#guard runText .sub subText (-9223372036854775807) (-1) == some (some (-9223372036854775806))
-- mir98-0146: sub64
#guard runText .sub subText (-9223372036854775807) (0) == some (some (-9223372036854775807))
-- mir98-0147: sub64
#guard runText .sub subText (-9223372036854775807) (1) == some (some (-9223372036854775808))
-- mir98-0148: sub64
#guard runText .sub subText (-9223372036854775807) (2) == some (none)
-- mir98-0149: sub64
#guard runText .sub subText (-9223372036854775807) (9223372036854775806) == some (none)
-- mir98-0150: sub64
#guard runText .sub subText (-9223372036854775807) (9223372036854775807) == some (none)
-- mir98-0151: sub64
#guard runText .sub subText (-2) (-9223372036854775808) == some (some (9223372036854775806))
-- mir98-0152: sub64
#guard runText .sub subText (-2) (-9223372036854775807) == some (some (9223372036854775805))
-- mir98-0153: sub64
#guard runText .sub subText (-2) (-2) == some (some (0))
-- mir98-0154: sub64
#guard runText .sub subText (-2) (-1) == some (some (-1))
-- mir98-0155: sub64
#guard runText .sub subText (-2) (0) == some (some (-2))
-- mir98-0156: sub64
#guard runText .sub subText (-2) (1) == some (some (-3))
-- mir98-0157: sub64
#guard runText .sub subText (-2) (2) == some (some (-4))
-- mir98-0158: sub64
#guard runText .sub subText (-2) (9223372036854775806) == some (some (-9223372036854775808))
-- mir98-0159: sub64
#guard runText .sub subText (-2) (9223372036854775807) == some (none)
-- mir98-0160: sub64
#guard runText .sub subText (-1) (-9223372036854775808) == some (some (9223372036854775807))
-- mir98-0161: sub64
#guard runText .sub subText (-1) (-9223372036854775807) == some (some (9223372036854775806))
-- mir98-0162: sub64
#guard runText .sub subText (-1) (-2) == some (some (1))
-- mir98-0163: sub64
#guard runText .sub subText (-1) (-1) == some (some (0))
-- mir98-0164: sub64
#guard runText .sub subText (-1) (0) == some (some (-1))
-- mir98-0165: sub64
#guard runText .sub subText (-1) (1) == some (some (-2))
-- mir98-0166: sub64
#guard runText .sub subText (-1) (2) == some (some (-3))
-- mir98-0167: sub64
#guard runText .sub subText (-1) (9223372036854775806) == some (some (-9223372036854775807))
-- mir98-0168: sub64
#guard runText .sub subText (-1) (9223372036854775807) == some (some (-9223372036854775808))
-- mir98-0169: sub64
#guard runText .sub subText (0) (-9223372036854775808) == some (none)
-- mir98-0170: sub64
#guard runText .sub subText (0) (-9223372036854775807) == some (some (9223372036854775807))
-- mir98-0171: sub64
#guard runText .sub subText (0) (-2) == some (some (2))
-- mir98-0172: sub64
#guard runText .sub subText (0) (-1) == some (some (1))
-- mir98-0173: sub64
#guard runText .sub subText (0) (0) == some (some (0))
-- mir98-0174: sub64
#guard runText .sub subText (0) (1) == some (some (-1))
-- mir98-0175: sub64
#guard runText .sub subText (0) (2) == some (some (-2))
-- mir98-0176: sub64
#guard runText .sub subText (0) (9223372036854775806) == some (some (-9223372036854775806))
-- mir98-0177: sub64
#guard runText .sub subText (0) (9223372036854775807) == some (some (-9223372036854775807))
-- mir98-0178: sub64
#guard runText .sub subText (1) (-9223372036854775808) == some (none)
-- mir98-0179: sub64
#guard runText .sub subText (1) (-9223372036854775807) == some (none)
-- mir98-0180: sub64
#guard runText .sub subText (1) (-2) == some (some (3))
-- mir98-0181: sub64
#guard runText .sub subText (1) (-1) == some (some (2))
-- mir98-0182: sub64
#guard runText .sub subText (1) (0) == some (some (1))
-- mir98-0183: sub64
#guard runText .sub subText (1) (1) == some (some (0))
-- mir98-0184: sub64
#guard runText .sub subText (1) (2) == some (some (-1))
-- mir98-0185: sub64
#guard runText .sub subText (1) (9223372036854775806) == some (some (-9223372036854775805))
-- mir98-0186: sub64
#guard runText .sub subText (1) (9223372036854775807) == some (some (-9223372036854775806))
-- mir98-0187: sub64
#guard runText .sub subText (2) (-9223372036854775808) == some (none)
-- mir98-0188: sub64
#guard runText .sub subText (2) (-9223372036854775807) == some (none)
-- mir98-0189: sub64
#guard runText .sub subText (2) (-2) == some (some (4))
-- mir98-0190: sub64
#guard runText .sub subText (2) (-1) == some (some (3))
-- mir98-0191: sub64
#guard runText .sub subText (2) (0) == some (some (2))
-- mir98-0192: sub64
#guard runText .sub subText (2) (1) == some (some (1))
-- mir98-0193: sub64
#guard runText .sub subText (2) (2) == some (some (0))
-- mir98-0194: sub64
#guard runText .sub subText (2) (9223372036854775806) == some (some (-9223372036854775804))
-- mir98-0195: sub64
#guard runText .sub subText (2) (9223372036854775807) == some (some (-9223372036854775805))
-- mir98-0196: sub64
#guard runText .sub subText (9223372036854775806) (-9223372036854775808) == some (none)
-- mir98-0197: sub64
#guard runText .sub subText (9223372036854775806) (-9223372036854775807) == some (none)
-- mir98-0198: sub64
#guard runText .sub subText (9223372036854775806) (-2) == some (none)
-- mir98-0199: sub64
#guard runText .sub subText (9223372036854775806) (-1) == some (some (9223372036854775807))
-- mir98-0200: sub64
#guard runText .sub subText (9223372036854775806) (0) == some (some (9223372036854775806))
-- mir98-0201: sub64
#guard runText .sub subText (9223372036854775806) (1) == some (some (9223372036854775805))
-- mir98-0202: sub64
#guard runText .sub subText (9223372036854775806) (2) == some (some (9223372036854775804))
-- mir98-0203: sub64
#guard runText .sub subText (9223372036854775806) (9223372036854775806) == some (some (0))
-- mir98-0204: sub64
#guard runText .sub subText (9223372036854775806) (9223372036854775807) == some (some (-1))
-- mir98-0205: sub64
#guard runText .sub subText (9223372036854775807) (-9223372036854775808) == some (none)
-- mir98-0206: sub64
#guard runText .sub subText (9223372036854775807) (-9223372036854775807) == some (none)
-- mir98-0207: sub64
#guard runText .sub subText (9223372036854775807) (-2) == some (none)
-- mir98-0208: sub64
#guard runText .sub subText (9223372036854775807) (-1) == some (none)
-- mir98-0209: sub64
#guard runText .sub subText (9223372036854775807) (0) == some (some (9223372036854775807))
-- mir98-0210: sub64
#guard runText .sub subText (9223372036854775807) (1) == some (some (9223372036854775806))
-- mir98-0211: sub64
#guard runText .sub subText (9223372036854775807) (2) == some (some (9223372036854775805))
-- mir98-0212: sub64
#guard runText .sub subText (9223372036854775807) (9223372036854775806) == some (some (1))
-- mir98-0213: sub64
#guard runText .sub subText (9223372036854775807) (9223372036854775807) == some (some (0))
-- mir98-0214: mul64
#guard runText .mul mulText (-9223372036854775808) (-9223372036854775808) == some (none)
-- mir98-0215: mul64
#guard runText .mul mulText (-9223372036854775808) (-9223372036854775807) == some (none)
-- mir98-0216: mul64
#guard runText .mul mulText (-9223372036854775808) (-2) == some (none)
-- mir98-0217: mul64
#guard runText .mul mulText (-9223372036854775808) (-1) == some (none)
-- mir98-0218: mul64
#guard runText .mul mulText (-9223372036854775808) (0) == some (some (0))
-- mir98-0219: mul64
#guard runText .mul mulText (-9223372036854775808) (1) == some (some (-9223372036854775808))
-- mir98-0220: mul64
#guard runText .mul mulText (-9223372036854775808) (2) == some (none)
-- mir98-0221: mul64
#guard runText .mul mulText (-9223372036854775808) (9223372036854775806) == some (none)
-- mir98-0222: mul64
#guard runText .mul mulText (-9223372036854775808) (9223372036854775807) == some (none)
-- mir98-0223: mul64
#guard runText .mul mulText (-9223372036854775807) (-9223372036854775808) == some (none)
-- mir98-0224: mul64
#guard runText .mul mulText (-9223372036854775807) (-9223372036854775807) == some (none)
-- mir98-0225: mul64
#guard runText .mul mulText (-9223372036854775807) (-2) == some (none)
-- mir98-0226: mul64
#guard runText .mul mulText (-9223372036854775807) (-1) == some (some (9223372036854775807))
-- mir98-0227: mul64
#guard runText .mul mulText (-9223372036854775807) (0) == some (some (0))
-- mir98-0228: mul64
#guard runText .mul mulText (-9223372036854775807) (1) == some (some (-9223372036854775807))
-- mir98-0229: mul64
#guard runText .mul mulText (-9223372036854775807) (2) == some (none)
-- mir98-0230: mul64
#guard runText .mul mulText (-9223372036854775807) (9223372036854775806) == some (none)
-- mir98-0231: mul64
#guard runText .mul mulText (-9223372036854775807) (9223372036854775807) == some (none)
-- mir98-0232: mul64
#guard runText .mul mulText (-2) (-9223372036854775808) == some (none)
-- mir98-0233: mul64
#guard runText .mul mulText (-2) (-9223372036854775807) == some (none)
-- mir98-0234: mul64
#guard runText .mul mulText (-2) (-2) == some (some (4))
-- mir98-0235: mul64
#guard runText .mul mulText (-2) (-1) == some (some (2))
-- mir98-0236: mul64
#guard runText .mul mulText (-2) (0) == some (some (0))
-- mir98-0237: mul64
#guard runText .mul mulText (-2) (1) == some (some (-2))
-- mir98-0238: mul64
#guard runText .mul mulText (-2) (2) == some (some (-4))
-- mir98-0239: mul64
#guard runText .mul mulText (-2) (9223372036854775806) == some (none)
-- mir98-0240: mul64
#guard runText .mul mulText (-2) (9223372036854775807) == some (none)
-- mir98-0241: mul64
#guard runText .mul mulText (-1) (-9223372036854775808) == some (none)
-- mir98-0242: mul64
#guard runText .mul mulText (-1) (-9223372036854775807) == some (some (9223372036854775807))
-- mir98-0243: mul64
#guard runText .mul mulText (-1) (-2) == some (some (2))
-- mir98-0244: mul64
#guard runText .mul mulText (-1) (-1) == some (some (1))
-- mir98-0245: mul64
#guard runText .mul mulText (-1) (0) == some (some (0))
-- mir98-0246: mul64
#guard runText .mul mulText (-1) (1) == some (some (-1))
-- mir98-0247: mul64
#guard runText .mul mulText (-1) (2) == some (some (-2))
-- mir98-0248: mul64
#guard runText .mul mulText (-1) (9223372036854775806) == some (some (-9223372036854775806))
-- mir98-0249: mul64
#guard runText .mul mulText (-1) (9223372036854775807) == some (some (-9223372036854775807))
-- mir98-0250: mul64
#guard runText .mul mulText (0) (-9223372036854775808) == some (some (0))
-- mir98-0251: mul64
#guard runText .mul mulText (0) (-9223372036854775807) == some (some (0))
-- mir98-0252: mul64
#guard runText .mul mulText (0) (-2) == some (some (0))
-- mir98-0253: mul64
#guard runText .mul mulText (0) (-1) == some (some (0))
-- mir98-0254: mul64
#guard runText .mul mulText (0) (0) == some (some (0))
-- mir98-0255: mul64
#guard runText .mul mulText (0) (1) == some (some (0))
-- mir98-0256: mul64
#guard runText .mul mulText (0) (2) == some (some (0))
-- mir98-0257: mul64
#guard runText .mul mulText (0) (9223372036854775806) == some (some (0))
-- mir98-0258: mul64
#guard runText .mul mulText (0) (9223372036854775807) == some (some (0))
-- mir98-0259: mul64
#guard runText .mul mulText (1) (-9223372036854775808) == some (some (-9223372036854775808))
-- mir98-0260: mul64
#guard runText .mul mulText (1) (-9223372036854775807) == some (some (-9223372036854775807))
-- mir98-0261: mul64
#guard runText .mul mulText (1) (-2) == some (some (-2))
-- mir98-0262: mul64
#guard runText .mul mulText (1) (-1) == some (some (-1))
-- mir98-0263: mul64
#guard runText .mul mulText (1) (0) == some (some (0))
-- mir98-0264: mul64
#guard runText .mul mulText (1) (1) == some (some (1))
-- mir98-0265: mul64
#guard runText .mul mulText (1) (2) == some (some (2))
-- mir98-0266: mul64
#guard runText .mul mulText (1) (9223372036854775806) == some (some (9223372036854775806))
-- mir98-0267: mul64
#guard runText .mul mulText (1) (9223372036854775807) == some (some (9223372036854775807))
-- mir98-0268: mul64
#guard runText .mul mulText (2) (-9223372036854775808) == some (none)
-- mir98-0269: mul64
#guard runText .mul mulText (2) (-9223372036854775807) == some (none)
-- mir98-0270: mul64
#guard runText .mul mulText (2) (-2) == some (some (-4))
-- mir98-0271: mul64
#guard runText .mul mulText (2) (-1) == some (some (-2))
-- mir98-0272: mul64
#guard runText .mul mulText (2) (0) == some (some (0))
-- mir98-0273: mul64
#guard runText .mul mulText (2) (1) == some (some (2))
-- mir98-0274: mul64
#guard runText .mul mulText (2) (2) == some (some (4))
-- mir98-0275: mul64
#guard runText .mul mulText (2) (9223372036854775806) == some (none)
-- mir98-0276: mul64
#guard runText .mul mulText (2) (9223372036854775807) == some (none)
-- mir98-0277: mul64
#guard runText .mul mulText (9223372036854775806) (-9223372036854775808) == some (none)
-- mir98-0278: mul64
#guard runText .mul mulText (9223372036854775806) (-9223372036854775807) == some (none)
-- mir98-0279: mul64
#guard runText .mul mulText (9223372036854775806) (-2) == some (none)
-- mir98-0280: mul64
#guard runText .mul mulText (9223372036854775806) (-1) == some (some (-9223372036854775806))
-- mir98-0281: mul64
#guard runText .mul mulText (9223372036854775806) (0) == some (some (0))
-- mir98-0282: mul64
#guard runText .mul mulText (9223372036854775806) (1) == some (some (9223372036854775806))
-- mir98-0283: mul64
#guard runText .mul mulText (9223372036854775806) (2) == some (none)
-- mir98-0284: mul64
#guard runText .mul mulText (9223372036854775806) (9223372036854775806) == some (none)
-- mir98-0285: mul64
#guard runText .mul mulText (9223372036854775806) (9223372036854775807) == some (none)
-- mir98-0286: mul64
#guard runText .mul mulText (9223372036854775807) (-9223372036854775808) == some (none)
-- mir98-0287: mul64
#guard runText .mul mulText (9223372036854775807) (-9223372036854775807) == some (none)
-- mir98-0288: mul64
#guard runText .mul mulText (9223372036854775807) (-2) == some (none)
-- mir98-0289: mul64
#guard runText .mul mulText (9223372036854775807) (-1) == some (some (-9223372036854775807))
-- mir98-0290: mul64
#guard runText .mul mulText (9223372036854775807) (0) == some (some (0))
-- mir98-0291: mul64
#guard runText .mul mulText (9223372036854775807) (1) == some (some (9223372036854775807))
-- mir98-0292: mul64
#guard runText .mul mulText (9223372036854775807) (2) == some (none)
-- mir98-0293: mul64
#guard runText .mul mulText (9223372036854775807) (9223372036854775806) == some (none)
-- mir98-0294: mul64
#guard runText .mul mulText (9223372036854775807) (9223372036854775807) == some (none)
-- mir98-0295: dead_local_read
#guard (step 1 2 {} .projectWord).isNone
-- mir98-0296: double_live
#guard (steps 1 2 [.live .word, .live .word] {}).isNone
-- mir98-0297: dead_local_write
#guard (step 1 2 {} (.overflow .add)).isNone
-- mir98-0298: uninitialized_word
#guard (steps 1 2 [.live .word, .someResult] {}).isNone
-- mir98-0299: return_uninitialized
#guard (run 1 2 [(0, ⟨[], .ret⟩)]).isNone
-- mir98-0300: fuel_exhausted
#guard (run 1 2 [(0, ⟨[], .jump 0⟩)]).isNone

end AxiomInfer.L4Campaign.Round98

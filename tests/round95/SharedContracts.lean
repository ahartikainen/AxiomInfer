import AxiomInferRound95.WordLoops
import AxiomInferRound95.TrajectoryBounds
import AxiomInferRound95.KernelBounds
import AxiomInferRound95.RankTree

namespace AxiomInfer.L4Campaign.Round95
open AxiomInfer.NativeReference AxiomInfer.Execution

-- contracts95-0001: narrow_unsigned
#guard narrowUnsigned 0 == some (0)
-- contracts95-0002: narrow_unsigned
#guard narrowUnsigned 1 == some (1)
-- contracts95-0003: narrow_unsigned
#guard narrowUnsigned 4294967295 == some (4294967295)
-- contracts95-0004: narrow_unsigned
#guard narrowUnsigned 18446744073709551614 == some (18446744073709551614)
-- contracts95-0005: narrow_unsigned
#guard narrowUnsigned 18446744073709551615 == some (18446744073709551615)
-- contracts95-0006: narrow_unsigned
#guard narrowUnsigned 18446744073709551616 == none
-- contracts95-0007: narrow_unsigned
#guard narrowUnsigned 18446744073709551617 == none
-- contracts95-0008: narrow_unsigned
#guard narrowUnsigned 340282366920938463463374607431768211456 == none
-- contracts95-0009: pack_loop
#guard packLoop 0 0 0 == none
-- contracts95-0010: pack_loop
#guard packLoop 0 0 1 == none
-- contracts95-0011: pack_loop
#guard packLoop 0 0 18446744073709551615 == none
-- contracts95-0012: pack_loop
#guard packLoop 0 1 0 == none
-- contracts95-0013: pack_loop
#guard packLoop 0 1 1 == none
-- contracts95-0014: pack_loop
#guard packLoop 0 1 18446744073709551615 == none
-- contracts95-0015: pack_loop
#guard packLoop 0 4294967296 0 == none
-- contracts95-0016: pack_loop
#guard packLoop 0 4294967296 1 == none
-- contracts95-0017: pack_loop
#guard packLoop 0 4294967296 18446744073709551615 == none
-- contracts95-0018: pack_loop
#guard packLoop 0 18446744073709551615 0 == none
-- contracts95-0019: pack_loop
#guard packLoop 0 18446744073709551615 1 == none
-- contracts95-0020: pack_loop
#guard packLoop 0 18446744073709551615 18446744073709551615 == none
-- contracts95-0021: pack_loop
#guard packLoop 1 0 0 == some (0)
-- contracts95-0022: pack_loop
#guard packLoop 1 0 1 == none
-- contracts95-0023: pack_loop
#guard packLoop 1 0 18446744073709551615 == none
-- contracts95-0024: pack_loop
#guard packLoop 1 1 0 == some (1)
-- contracts95-0025: pack_loop
#guard packLoop 1 1 1 == none
-- contracts95-0026: pack_loop
#guard packLoop 1 1 18446744073709551615 == none
-- contracts95-0027: pack_loop
#guard packLoop 1 4294967296 0 == some (4294967296)
-- contracts95-0028: pack_loop
#guard packLoop 1 4294967296 1 == none
-- contracts95-0029: pack_loop
#guard packLoop 1 4294967296 18446744073709551615 == none
-- contracts95-0030: pack_loop
#guard packLoop 1 18446744073709551615 0 == some (18446744073709551615)
-- contracts95-0031: pack_loop
#guard packLoop 1 18446744073709551615 1 == none
-- contracts95-0032: pack_loop
#guard packLoop 1 18446744073709551615 18446744073709551615 == none
-- contracts95-0033: pack_loop
#guard packLoop 2 0 0 == some (0)
-- contracts95-0034: pack_loop
#guard packLoop 2 0 1 == some (1)
-- contracts95-0035: pack_loop
#guard packLoop 2 0 18446744073709551615 == none
-- contracts95-0036: pack_loop
#guard packLoop 2 1 0 == some (2)
-- contracts95-0037: pack_loop
#guard packLoop 2 1 1 == some (3)
-- contracts95-0038: pack_loop
#guard packLoop 2 1 18446744073709551615 == none
-- contracts95-0039: pack_loop
#guard packLoop 2 4294967296 0 == some (8589934592)
-- contracts95-0040: pack_loop
#guard packLoop 2 4294967296 1 == some (8589934593)
-- contracts95-0041: pack_loop
#guard packLoop 2 4294967296 18446744073709551615 == none
-- contracts95-0042: pack_loop
#guard packLoop 2 18446744073709551615 0 == none
-- contracts95-0043: pack_loop
#guard packLoop 2 18446744073709551615 1 == none
-- contracts95-0044: pack_loop
#guard packLoop 2 18446744073709551615 18446744073709551615 == none
-- contracts95-0045: pack_loop
#guard packLoop 3 0 0 == some (0)
-- contracts95-0046: pack_loop
#guard packLoop 3 0 1 == some (1)
-- contracts95-0047: pack_loop
#guard packLoop 3 0 18446744073709551615 == none
-- contracts95-0048: pack_loop
#guard packLoop 3 1 0 == some (3)
-- contracts95-0049: pack_loop
#guard packLoop 3 1 1 == some (4)
-- contracts95-0050: pack_loop
#guard packLoop 3 1 18446744073709551615 == none
-- contracts95-0051: pack_loop
#guard packLoop 3 4294967296 0 == some (12884901888)
-- contracts95-0052: pack_loop
#guard packLoop 3 4294967296 1 == some (12884901889)
-- contracts95-0053: pack_loop
#guard packLoop 3 4294967296 18446744073709551615 == none
-- contracts95-0054: pack_loop
#guard packLoop 3 18446744073709551615 0 == none
-- contracts95-0055: pack_loop
#guard packLoop 3 18446744073709551615 1 == none
-- contracts95-0056: pack_loop
#guard packLoop 3 18446744073709551615 18446744073709551615 == none
-- contracts95-0057: pack_loop
#guard packLoop 4294967296 0 0 == some (0)
-- contracts95-0058: pack_loop
#guard packLoop 4294967296 0 1 == some (1)
-- contracts95-0059: pack_loop
#guard packLoop 4294967296 0 18446744073709551615 == none
-- contracts95-0060: pack_loop
#guard packLoop 4294967296 1 0 == some (4294967296)
-- contracts95-0061: pack_loop
#guard packLoop 4294967296 1 1 == some (4294967297)
-- contracts95-0062: pack_loop
#guard packLoop 4294967296 1 18446744073709551615 == none
-- contracts95-0063: pack_loop
#guard packLoop 4294967296 4294967296 0 == none
-- contracts95-0064: pack_loop
#guard packLoop 4294967296 4294967296 1 == none
-- contracts95-0065: pack_loop
#guard packLoop 4294967296 4294967296 18446744073709551615 == none
-- contracts95-0066: pack_loop
#guard packLoop 4294967296 18446744073709551615 0 == none
-- contracts95-0067: pack_loop
#guard packLoop 4294967296 18446744073709551615 1 == none
-- contracts95-0068: pack_loop
#guard packLoop 4294967296 18446744073709551615 18446744073709551615 == none
-- contracts95-0069: pack_loop
#guard packLoop 18446744073709551615 0 0 == some (0)
-- contracts95-0070: pack_loop
#guard packLoop 18446744073709551615 0 1 == some (1)
-- contracts95-0071: pack_loop
#guard packLoop 18446744073709551615 0 18446744073709551615 == none
-- contracts95-0072: pack_loop
#guard packLoop 18446744073709551615 1 0 == some (18446744073709551615)
-- contracts95-0073: pack_loop
#guard packLoop 18446744073709551615 1 1 == none
-- contracts95-0074: pack_loop
#guard packLoop 18446744073709551615 1 18446744073709551615 == none
-- contracts95-0075: pack_loop
#guard packLoop 18446744073709551615 4294967296 0 == none
-- contracts95-0076: pack_loop
#guard packLoop 18446744073709551615 4294967296 1 == none
-- contracts95-0077: pack_loop
#guard packLoop 18446744073709551615 4294967296 18446744073709551615 == none
-- contracts95-0078: pack_loop
#guard packLoop 18446744073709551615 18446744073709551615 0 == none
-- contracts95-0079: pack_loop
#guard packLoop 18446744073709551615 18446744073709551615 1 == none
-- contracts95-0080: pack_loop
#guard packLoop 18446744073709551615 18446744073709551615 18446744073709551615 == none
-- contracts95-0081: scan_from
#guard scanFrom 19 0 [] == none
-- contracts95-0082: resample_loop
#guard resampleLoop [] 0 == .zeroTotal
-- contracts95-0083: scan_from
#guard scanFrom 19 1 [] == none
-- contracts95-0084: resample_loop
#guard resampleLoop [] 1 == .zeroTotal
-- contracts95-0085: scan_from
#guard scanFrom 19 2 [] == none
-- contracts95-0086: resample_loop
#guard resampleLoop [] 2 == .zeroTotal
-- contracts95-0087: scan_from
#guard scanFrom 19 3 [] == none
-- contracts95-0088: resample_loop
#guard resampleLoop [] 3 == .zeroTotal
-- contracts95-0089: scan_from
#guard scanFrom 19 4 [] == none
-- contracts95-0090: resample_loop
#guard resampleLoop [] 4 == .zeroTotal
-- contracts95-0091: scan_from
#guard scanFrom 19 5 [] == none
-- contracts95-0092: resample_loop
#guard resampleLoop [] 5 == .zeroTotal
-- contracts95-0093: scan_from
#guard scanFrom 19 18446744073709551614 [] == none
-- contracts95-0094: resample_loop
#guard resampleLoop [] 18446744073709551614 == .zeroTotal
-- contracts95-0095: scan_from
#guard scanFrom 19 18446744073709551615 [] == none
-- contracts95-0096: resample_loop
#guard resampleLoop [] 18446744073709551615 == .zeroTotal
-- contracts95-0097: scan_from
#guard scanFrom 19 0 [0] == none
-- contracts95-0098: resample_loop
#guard resampleLoop [0] 0 == .zeroTotal
-- contracts95-0099: scan_from
#guard scanFrom 19 1 [0] == none
-- contracts95-0100: resample_loop
#guard resampleLoop [0] 1 == .zeroTotal
-- contracts95-0101: scan_from
#guard scanFrom 19 2 [0] == none
-- contracts95-0102: resample_loop
#guard resampleLoop [0] 2 == .zeroTotal
-- contracts95-0103: scan_from
#guard scanFrom 19 3 [0] == none
-- contracts95-0104: resample_loop
#guard resampleLoop [0] 3 == .zeroTotal
-- contracts95-0105: scan_from
#guard scanFrom 19 4 [0] == none
-- contracts95-0106: resample_loop
#guard resampleLoop [0] 4 == .zeroTotal
-- contracts95-0107: scan_from
#guard scanFrom 19 5 [0] == none
-- contracts95-0108: resample_loop
#guard resampleLoop [0] 5 == .zeroTotal
-- contracts95-0109: scan_from
#guard scanFrom 19 18446744073709551614 [0] == none
-- contracts95-0110: resample_loop
#guard resampleLoop [0] 18446744073709551614 == .zeroTotal
-- contracts95-0111: scan_from
#guard scanFrom 19 18446744073709551615 [0] == none
-- contracts95-0112: resample_loop
#guard resampleLoop [0] 18446744073709551615 == .zeroTotal
-- contracts95-0113: scan_from
#guard scanFrom 19 0 [1] == some (19)
-- contracts95-0114: resample_loop
#guard resampleLoop [1] 0 == .ancestor 0
-- contracts95-0115: scan_from
#guard scanFrom 19 1 [1] == none
-- contracts95-0116: resample_loop
#guard resampleLoop [1] 1 == .ancestor 0
-- contracts95-0117: scan_from
#guard scanFrom 19 2 [1] == none
-- contracts95-0118: resample_loop
#guard resampleLoop [1] 2 == .ancestor 0
-- contracts95-0119: scan_from
#guard scanFrom 19 3 [1] == none
-- contracts95-0120: resample_loop
#guard resampleLoop [1] 3 == .ancestor 0
-- contracts95-0121: scan_from
#guard scanFrom 19 4 [1] == none
-- contracts95-0122: resample_loop
#guard resampleLoop [1] 4 == .ancestor 0
-- contracts95-0123: scan_from
#guard scanFrom 19 5 [1] == none
-- contracts95-0124: resample_loop
#guard resampleLoop [1] 5 == .ancestor 0
-- contracts95-0125: scan_from
#guard scanFrom 19 18446744073709551614 [1] == none
-- contracts95-0126: resample_loop
#guard resampleLoop [1] 18446744073709551614 == .ancestor 0
-- contracts95-0127: scan_from
#guard scanFrom 19 18446744073709551615 [1] == none
-- contracts95-0128: resample_loop
#guard resampleLoop [1] 18446744073709551615 == .ancestor 0
-- contracts95-0129: scan_from
#guard scanFrom 19 0 [0, 2, 0, 3] == some (20)
-- contracts95-0130: resample_loop
#guard resampleLoop [0, 2, 0, 3] 0 == .ancestor 1
-- contracts95-0131: scan_from
#guard scanFrom 19 1 [0, 2, 0, 3] == some (20)
-- contracts95-0132: resample_loop
#guard resampleLoop [0, 2, 0, 3] 1 == .ancestor 1
-- contracts95-0133: scan_from
#guard scanFrom 19 2 [0, 2, 0, 3] == some (22)
-- contracts95-0134: resample_loop
#guard resampleLoop [0, 2, 0, 3] 2 == .ancestor 3
-- contracts95-0135: scan_from
#guard scanFrom 19 3 [0, 2, 0, 3] == some (22)
-- contracts95-0136: resample_loop
#guard resampleLoop [0, 2, 0, 3] 3 == .ancestor 3
-- contracts95-0137: scan_from
#guard scanFrom 19 4 [0, 2, 0, 3] == some (22)
-- contracts95-0138: resample_loop
#guard resampleLoop [0, 2, 0, 3] 4 == .ancestor 3
-- contracts95-0139: scan_from
#guard scanFrom 19 5 [0, 2, 0, 3] == none
-- contracts95-0140: resample_loop
#guard resampleLoop [0, 2, 0, 3] 5 == .ancestor 1
-- contracts95-0141: scan_from
#guard scanFrom 19 18446744073709551614 [0, 2, 0, 3] == none
-- contracts95-0142: resample_loop
#guard resampleLoop [0, 2, 0, 3] 18446744073709551614 == .ancestor 3
-- contracts95-0143: scan_from
#guard scanFrom 19 18446744073709551615 [0, 2, 0, 3] == none
-- contracts95-0144: resample_loop
#guard resampleLoop [0, 2, 0, 3] 18446744073709551615 == .retry
-- contracts95-0145: scan_from
#guard scanFrom 19 0 [3, 0, 1] == some (19)
-- contracts95-0146: resample_loop
#guard resampleLoop [3, 0, 1] 0 == .ancestor 0
-- contracts95-0147: scan_from
#guard scanFrom 19 1 [3, 0, 1] == some (19)
-- contracts95-0148: resample_loop
#guard resampleLoop [3, 0, 1] 1 == .ancestor 0
-- contracts95-0149: scan_from
#guard scanFrom 19 2 [3, 0, 1] == some (19)
-- contracts95-0150: resample_loop
#guard resampleLoop [3, 0, 1] 2 == .ancestor 0
-- contracts95-0151: scan_from
#guard scanFrom 19 3 [3, 0, 1] == some (21)
-- contracts95-0152: resample_loop
#guard resampleLoop [3, 0, 1] 3 == .ancestor 2
-- contracts95-0153: scan_from
#guard scanFrom 19 4 [3, 0, 1] == none
-- contracts95-0154: resample_loop
#guard resampleLoop [3, 0, 1] 4 == .ancestor 0
-- contracts95-0155: scan_from
#guard scanFrom 19 5 [3, 0, 1] == none
-- contracts95-0156: resample_loop
#guard resampleLoop [3, 0, 1] 5 == .ancestor 0
-- contracts95-0157: scan_from
#guard scanFrom 19 18446744073709551614 [3, 0, 1] == none
-- contracts95-0158: resample_loop
#guard resampleLoop [3, 0, 1] 18446744073709551614 == .ancestor 0
-- contracts95-0159: scan_from
#guard scanFrom 19 18446744073709551615 [3, 0, 1] == none
-- contracts95-0160: resample_loop
#guard resampleLoop [3, 0, 1] 18446744073709551615 == .ancestor 2
-- contracts95-0161: scan_from
#guard scanFrom 19 0 [18446744073709551615, 1] == some (19)
-- contracts95-0162: resample_loop
#guard resampleLoop [18446744073709551615, 1] 0 == .ancestor 0
-- contracts95-0163: scan_from
#guard scanFrom 19 1 [18446744073709551615, 1] == some (19)
-- contracts95-0164: resample_loop
#guard resampleLoop [18446744073709551615, 1] 1 == .ancestor 0
-- contracts95-0165: scan_from
#guard scanFrom 19 2 [18446744073709551615, 1] == some (19)
-- contracts95-0166: resample_loop
#guard resampleLoop [18446744073709551615, 1] 2 == .ancestor 0
-- contracts95-0167: scan_from
#guard scanFrom 19 3 [18446744073709551615, 1] == some (19)
-- contracts95-0168: resample_loop
#guard resampleLoop [18446744073709551615, 1] 3 == .ancestor 0
-- contracts95-0169: scan_from
#guard scanFrom 19 4 [18446744073709551615, 1] == some (19)
-- contracts95-0170: resample_loop
#guard resampleLoop [18446744073709551615, 1] 4 == .ancestor 0
-- contracts95-0171: scan_from
#guard scanFrom 19 5 [18446744073709551615, 1] == some (19)
-- contracts95-0172: resample_loop
#guard resampleLoop [18446744073709551615, 1] 5 == .ancestor 0
-- contracts95-0173: scan_from
#guard scanFrom 19 18446744073709551614 [18446744073709551615, 1] == some (19)
-- contracts95-0174: resample_loop
#guard resampleLoop [18446744073709551615, 1] 18446744073709551614 == .ancestor 0
-- contracts95-0175: scan_from
#guard scanFrom 19 18446744073709551615 [18446744073709551615, 1] == some (20)
-- contracts95-0176: resample_loop
#guard resampleLoop [18446744073709551615, 1] 18446744073709551615 == .ancestor 1
-- contracts95-0177: scan_from
#guard scanFrom 19 0 [18446744073709551615, 2] == some (19)
-- contracts95-0178: resample_loop
#guard resampleLoop [18446744073709551615, 2] 0 == .weightOverflow
-- contracts95-0179: scan_from
#guard scanFrom 19 1 [18446744073709551615, 2] == some (19)
-- contracts95-0180: resample_loop
#guard resampleLoop [18446744073709551615, 2] 1 == .weightOverflow
-- contracts95-0181: scan_from
#guard scanFrom 19 2 [18446744073709551615, 2] == some (19)
-- contracts95-0182: resample_loop
#guard resampleLoop [18446744073709551615, 2] 2 == .weightOverflow
-- contracts95-0183: scan_from
#guard scanFrom 19 3 [18446744073709551615, 2] == some (19)
-- contracts95-0184: resample_loop
#guard resampleLoop [18446744073709551615, 2] 3 == .weightOverflow
-- contracts95-0185: scan_from
#guard scanFrom 19 4 [18446744073709551615, 2] == some (19)
-- contracts95-0186: resample_loop
#guard resampleLoop [18446744073709551615, 2] 4 == .weightOverflow
-- contracts95-0187: scan_from
#guard scanFrom 19 5 [18446744073709551615, 2] == some (19)
-- contracts95-0188: resample_loop
#guard resampleLoop [18446744073709551615, 2] 5 == .weightOverflow
-- contracts95-0189: scan_from
#guard scanFrom 19 18446744073709551614 [18446744073709551615, 2] == some (19)
-- contracts95-0190: resample_loop
#guard resampleLoop [18446744073709551615, 2] 18446744073709551614 == .weightOverflow
-- contracts95-0191: scan_from
#guard scanFrom 19 18446744073709551615 [18446744073709551615, 2] == some (20)
-- contracts95-0192: resample_loop
#guard resampleLoop [18446744073709551615, 2] 18446744073709551615 == .weightOverflow
-- contracts95-0193: scan_from
#guard scanFrom 19 0 [0, 18446744073709551615, 18446744073709551615] == some (20)
-- contracts95-0194: resample_loop
#guard resampleLoop [0, 18446744073709551615, 18446744073709551615] 0 == .weightOverflow
-- contracts95-0195: scan_from
#guard scanFrom 19 1 [0, 18446744073709551615, 18446744073709551615] == some (20)
-- contracts95-0196: resample_loop
#guard resampleLoop [0, 18446744073709551615, 18446744073709551615] 1 == .weightOverflow
-- contracts95-0197: scan_from
#guard scanFrom 19 2 [0, 18446744073709551615, 18446744073709551615] == some (20)
-- contracts95-0198: resample_loop
#guard resampleLoop [0, 18446744073709551615, 18446744073709551615] 2 == .weightOverflow
-- contracts95-0199: scan_from
#guard scanFrom 19 3 [0, 18446744073709551615, 18446744073709551615] == some (20)
-- contracts95-0200: resample_loop
#guard resampleLoop [0, 18446744073709551615, 18446744073709551615] 3 == .weightOverflow
-- contracts95-0201: scan_from
#guard scanFrom 19 4 [0, 18446744073709551615, 18446744073709551615] == some (20)
-- contracts95-0202: resample_loop
#guard resampleLoop [0, 18446744073709551615, 18446744073709551615] 4 == .weightOverflow
-- contracts95-0203: scan_from
#guard scanFrom 19 5 [0, 18446744073709551615, 18446744073709551615] == some (20)
-- contracts95-0204: resample_loop
#guard resampleLoop [0, 18446744073709551615, 18446744073709551615] 5 == .weightOverflow
-- contracts95-0205: scan_from
#guard scanFrom 19 18446744073709551614 [0, 18446744073709551615, 18446744073709551615] == some (20)
-- contracts95-0206: resample_loop
#guard resampleLoop [0, 18446744073709551615, 18446744073709551615] 18446744073709551614 == .weightOverflow
-- contracts95-0207: scan_from
#guard scanFrom 19 18446744073709551615 [0, 18446744073709551615, 18446744073709551615] == some (21)
-- contracts95-0208: resample_loop
#guard resampleLoop [0, 18446744073709551615, 18446744073709551615] 18446744073709551615 == .weightOverflow
-- contracts95-0209: rank_wide
#guard rankWide 0 0 == .invalidBound
-- contracts95-0210: rank_wide
#guard rankWide 0 1 == .invalidBound
-- contracts95-0211: rank_wide
#guard rankWide 0 18446744073709551614 == .invalidBound
-- contracts95-0212: rank_wide
#guard rankWide 0 18446744073709551615 == .invalidBound
-- contracts95-0213: rank_wide
#guard rankWide 1 0 == .rank 0
-- contracts95-0214: rank_wide
#guard rankWide 1 1 == .rank 0
-- contracts95-0215: rank_wide
#guard rankWide 1 18446744073709551614 == .rank 0
-- contracts95-0216: rank_wide
#guard rankWide 1 18446744073709551615 == .rank 0
-- contracts95-0217: rank_wide
#guard rankWide 2 0 == .rank 0
-- contracts95-0218: rank_wide
#guard rankWide 2 1 == .rank 1
-- contracts95-0219: rank_wide
#guard rankWide 2 18446744073709551614 == .rank 0
-- contracts95-0220: rank_wide
#guard rankWide 2 18446744073709551615 == .rank 1
-- contracts95-0221: rank_wide
#guard rankWide 3 0 == .rank 0
-- contracts95-0222: rank_wide
#guard rankWide 3 1 == .rank 1
-- contracts95-0223: rank_wide
#guard rankWide 3 18446744073709551614 == .rank 2
-- contracts95-0224: rank_wide
#guard rankWide 3 18446744073709551615 == .retry
-- contracts95-0225: rank_wide
#guard rankWide 5 0 == .rank 0
-- contracts95-0226: rank_wide
#guard rankWide 5 1 == .rank 1
-- contracts95-0227: rank_wide
#guard rankWide 5 18446744073709551614 == .rank 4
-- contracts95-0228: rank_wide
#guard rankWide 5 18446744073709551615 == .retry
-- contracts95-0229: rank_wide
#guard rankWide 7 0 == .rank 0
-- contracts95-0230: rank_wide
#guard rankWide 7 1 == .rank 1
-- contracts95-0231: rank_wide
#guard rankWide 7 18446744073709551613 == .rank 6
-- contracts95-0232: rank_wide
#guard rankWide 7 18446744073709551614 == .retry
-- contracts95-0233: rank_wide
#guard rankWide 7 18446744073709551615 == .retry
-- contracts95-0234: rank_wide
#guard rankWide 4294967296 0 == .rank 0
-- contracts95-0235: rank_wide
#guard rankWide 4294967296 1 == .rank 1
-- contracts95-0236: rank_wide
#guard rankWide 4294967296 18446744073709551614 == .rank 4294967294
-- contracts95-0237: rank_wide
#guard rankWide 4294967296 18446744073709551615 == .rank 4294967295
-- contracts95-0238: rank_wide
#guard rankWide 9223372036854775809 0 == .rank 0
-- contracts95-0239: rank_wide
#guard rankWide 9223372036854775809 1 == .rank 1
-- contracts95-0240: rank_wide
#guard rankWide 9223372036854775809 9223372036854775808 == .rank 9223372036854775808
-- contracts95-0241: rank_wide
#guard rankWide 9223372036854775809 9223372036854775809 == .retry
-- contracts95-0242: rank_wide
#guard rankWide 9223372036854775809 18446744073709551614 == .retry
-- contracts95-0243: rank_wide
#guard rankWide 9223372036854775809 18446744073709551615 == .retry
-- contracts95-0244: rank_wide
#guard rankWide 18446744073709551615 0 == .rank 0
-- contracts95-0245: rank_wide
#guard rankWide 18446744073709551615 1 == .rank 1
-- contracts95-0246: rank_wide
#guard rankWide 18446744073709551615 18446744073709551614 == .rank 18446744073709551614
-- contracts95-0247: rank_wide
#guard rankWide 18446744073709551615 18446744073709551615 == .retry
-- contracts95-0248: rank_wide
#guard rankWide 18446744073709551616 0 == .rank 0
-- contracts95-0249: rank_wide
#guard rankWide 18446744073709551616 1 == .rank 1
-- contracts95-0250: rank_wide
#guard rankWide 18446744073709551616 18446744073709551614 == .rank 18446744073709551614
-- contracts95-0251: rank_wide
#guard rankWide 18446744073709551616 18446744073709551615 == .rank 18446744073709551615
-- contracts95-0252: rank_wide
#guard rankWide 18446744073709551617 0 == .invalidBound
-- contracts95-0253: rank_wide
#guard rankWide 18446744073709551617 1 == .invalidBound
-- contracts95-0254: rank_wide
#guard rankWide 18446744073709551617 18446744073709551614 == .invalidBound
-- contracts95-0255: rank_wide
#guard rankWide 18446744073709551617 18446744073709551615 == .invalidBound
-- contracts95-0256: rank_wide
#guard rankWide 340282366920938463463374607431768211455 0 == .invalidBound
-- contracts95-0257: rank_wide
#guard rankWide 340282366920938463463374607431768211455 1 == .invalidBound
-- contracts95-0258: rank_wide
#guard rankWide 340282366920938463463374607431768211455 18446744073709551614 == .invalidBound
-- contracts95-0259: rank_wide
#guard rankWide 340282366920938463463374607431768211455 18446744073709551615 == .invalidBound
-- contracts95-0260: mh_branch
#guard mhBranch (-9223372036854775808,-9223372036854775808) (-9223372036854775808,-9223372036854775808) (-9223372036854775808,-9223372036854775808) == .accept
-- contracts95-0261: mh_branch
#guard mhBranch (-9223372036854775808,-9223372036854775808) (-9223372036854775808,9223372036854775807) (-9223372036854775808,9223372036854775807) == .overflow
-- contracts95-0262: mh_branch
#guard mhBranch (-9223372036854775808,-9223372036854775808) (-5,-4) (-5,-4) == .accept
-- contracts95-0263: mh_branch
#guard mhBranch (-9223372036854775808,-9223372036854775808) (-2,-2) (-2,-2) == .accept
-- contracts95-0264: mh_branch
#guard mhBranch (-9223372036854775808,-9223372036854775808) (-2,1) (-2,1) == .accept
-- contracts95-0265: mh_branch
#guard mhBranch (-9223372036854775808,-9223372036854775808) (0,0) (0,0) == .accept
-- contracts95-0266: mh_branch
#guard mhBranch (-9223372036854775808,-9223372036854775808) (1,3) (1,3) == .accept
-- contracts95-0267: mh_branch
#guard mhBranch (-9223372036854775808,-9223372036854775808) (9223372036854775807,9223372036854775807) (9223372036854775807,9223372036854775807) == .accept
-- contracts95-0268: mh_branch
#guard mhBranch (-9223372036854775808,-9223372036854775808) (2,1) (2,1) == .invalidInterval
-- contracts95-0269: mh_branch
#guard mhBranch (-9223372036854775808,9223372036854775807) (-9223372036854775808,-9223372036854775808) (-5,-4) == .ambiguous
-- contracts95-0270: mh_branch
#guard mhBranch (-9223372036854775808,9223372036854775807) (-9223372036854775808,9223372036854775807) (-2,-2) == .overflow
-- contracts95-0271: mh_branch
#guard mhBranch (-9223372036854775808,9223372036854775807) (-5,-4) (-2,1) == .ambiguous
-- contracts95-0272: mh_branch
#guard mhBranch (-9223372036854775808,9223372036854775807) (-2,-2) (0,0) == .ambiguous
-- contracts95-0273: mh_branch
#guard mhBranch (-9223372036854775808,9223372036854775807) (-2,1) (1,3) == .ambiguous
-- contracts95-0274: mh_branch
#guard mhBranch (-9223372036854775808,9223372036854775807) (0,0) (9223372036854775807,9223372036854775807) == .ambiguous
-- contracts95-0275: mh_branch
#guard mhBranch (-9223372036854775808,9223372036854775807) (1,3) (2,1) == .invalidInterval
-- contracts95-0276: mh_branch
#guard mhBranch (-9223372036854775808,9223372036854775807) (9223372036854775807,9223372036854775807) (-9223372036854775808,-9223372036854775808) == .overflow
-- contracts95-0277: mh_branch
#guard mhBranch (-9223372036854775808,9223372036854775807) (2,1) (-9223372036854775808,9223372036854775807) == .invalidInterval
-- contracts95-0278: mh_branch
#guard mhBranch (-5,-4) (-9223372036854775808,-9223372036854775808) (-2,1) == .overflow
-- contracts95-0279: mh_branch
#guard mhBranch (-5,-4) (-9223372036854775808,9223372036854775807) (0,0) == .ambiguous
-- contracts95-0280: mh_branch
#guard mhBranch (-5,-4) (-5,-4) (1,3) == .ambiguous
-- contracts95-0281: mh_branch
#guard mhBranch (-5,-4) (-2,-2) (9223372036854775807,9223372036854775807) == .overflow
-- contracts95-0282: mh_branch
#guard mhBranch (-5,-4) (-2,1) (2,1) == .invalidInterval
-- contracts95-0283: mh_branch
#guard mhBranch (-5,-4) (0,0) (-9223372036854775808,-9223372036854775808) == .overflow
-- contracts95-0284: mh_branch
#guard mhBranch (-5,-4) (1,3) (-9223372036854775808,9223372036854775807) == .overflow
-- contracts95-0285: mh_branch
#guard mhBranch (-5,-4) (9223372036854775807,9223372036854775807) (-5,-4) == .overflow
-- contracts95-0286: mh_branch
#guard mhBranch (-5,-4) (2,1) (-2,-2) == .invalidInterval
-- contracts95-0287: mh_branch
#guard mhBranch (-2,-2) (-9223372036854775808,-9223372036854775808) (1,3) == .overflow
-- contracts95-0288: mh_branch
#guard mhBranch (-2,-2) (-9223372036854775808,9223372036854775807) (9223372036854775807,9223372036854775807) == .overflow
-- contracts95-0289: mh_branch
#guard mhBranch (-2,-2) (-5,-4) (2,1) == .invalidInterval
-- contracts95-0290: mh_branch
#guard mhBranch (-2,-2) (-2,-2) (-9223372036854775808,-9223372036854775808) == .accept
-- contracts95-0291: mh_branch
#guard mhBranch (-2,-2) (-2,1) (-9223372036854775808,9223372036854775807) == .overflow
-- contracts95-0292: mh_branch
#guard mhBranch (-2,-2) (0,0) (-5,-4) == .accept
-- contracts95-0293: mh_branch
#guard mhBranch (-2,-2) (1,3) (-2,-2) == .accept
-- contracts95-0294: mh_branch
#guard mhBranch (-2,-2) (9223372036854775807,9223372036854775807) (-2,1) == .overflow
-- contracts95-0295: mh_branch
#guard mhBranch (-2,-2) (2,1) (0,0) == .invalidInterval
-- contracts95-0296: mh_branch
#guard mhBranch (-2,1) (-9223372036854775808,-9223372036854775808) (2,1) == .invalidInterval
-- contracts95-0297: mh_branch
#guard mhBranch (-2,1) (-9223372036854775808,9223372036854775807) (-9223372036854775808,-9223372036854775808) == .overflow
-- contracts95-0298: mh_branch
#guard mhBranch (-2,1) (-5,-4) (-9223372036854775808,9223372036854775807) == .overflow
-- contracts95-0299: mh_branch
#guard mhBranch (-2,1) (-2,-2) (-5,-4) == .ambiguous
-- contracts95-0300: mh_branch
#guard mhBranch (-2,1) (-2,1) (-2,-2) == .ambiguous
-- contracts95-0301: mh_branch
#guard mhBranch (-2,1) (0,0) (-2,1) == .ambiguous
-- contracts95-0302: mh_branch
#guard mhBranch (-2,1) (1,3) (0,0) == .ambiguous
-- contracts95-0303: mh_branch
#guard mhBranch (-2,1) (9223372036854775807,9223372036854775807) (1,3) == .ambiguous
-- contracts95-0304: mh_branch
#guard mhBranch (-2,1) (2,1) (9223372036854775807,9223372036854775807) == .invalidInterval
-- contracts95-0305: mh_branch
#guard mhBranch (0,0) (-9223372036854775808,-9223372036854775808) (-9223372036854775808,9223372036854775807) == .overflow
-- contracts95-0306: mh_branch
#guard mhBranch (0,0) (-9223372036854775808,9223372036854775807) (-5,-4) == .overflow
-- contracts95-0307: mh_branch
#guard mhBranch (0,0) (-5,-4) (-2,-2) == .reject
-- contracts95-0308: mh_branch
#guard mhBranch (0,0) (-2,-2) (-2,1) == .ambiguous
-- contracts95-0309: mh_branch
#guard mhBranch (0,0) (-2,1) (0,0) == .ambiguous
-- contracts95-0310: mh_branch
#guard mhBranch (0,0) (0,0) (1,3) == .reject
-- contracts95-0311: mh_branch
#guard mhBranch (0,0) (1,3) (9223372036854775807,9223372036854775807) == .reject
-- contracts95-0312: mh_branch
#guard mhBranch (0,0) (9223372036854775807,9223372036854775807) (2,1) == .invalidInterval
-- contracts95-0313: mh_branch
#guard mhBranch (0,0) (2,1) (-9223372036854775808,-9223372036854775808) == .invalidInterval
-- contracts95-0314: mh_branch
#guard mhBranch (1,3) (-9223372036854775808,-9223372036854775808) (-2,-2) == .reject
-- contracts95-0315: mh_branch
#guard mhBranch (1,3) (-9223372036854775808,9223372036854775807) (-2,1) == .overflow
-- contracts95-0316: mh_branch
#guard mhBranch (1,3) (-5,-4) (0,0) == .reject
-- contracts95-0317: mh_branch
#guard mhBranch (1,3) (-2,-2) (1,3) == .reject
-- contracts95-0318: mh_branch
#guard mhBranch (1,3) (-2,1) (9223372036854775807,9223372036854775807) == .overflow
-- contracts95-0319: mh_branch
#guard mhBranch (1,3) (0,0) (2,1) == .invalidInterval
-- contracts95-0320: mh_branch
#guard mhBranch (1,3) (1,3) (-9223372036854775808,-9223372036854775808) == .overflow
-- contracts95-0321: mh_branch
#guard mhBranch (1,3) (9223372036854775807,9223372036854775807) (-9223372036854775808,9223372036854775807) == .overflow
-- contracts95-0322: mh_branch
#guard mhBranch (1,3) (2,1) (-5,-4) == .invalidInterval
-- contracts95-0323: mh_branch
#guard mhBranch (9223372036854775807,9223372036854775807) (-9223372036854775808,-9223372036854775808) (0,0) == .reject
-- contracts95-0324: mh_branch
#guard mhBranch (9223372036854775807,9223372036854775807) (-9223372036854775808,9223372036854775807) (1,3) == .overflow
-- contracts95-0325: mh_branch
#guard mhBranch (9223372036854775807,9223372036854775807) (-5,-4) (9223372036854775807,9223372036854775807) == .overflow
-- contracts95-0326: mh_branch
#guard mhBranch (9223372036854775807,9223372036854775807) (-2,-2) (2,1) == .invalidInterval
-- contracts95-0327: mh_branch
#guard mhBranch (9223372036854775807,9223372036854775807) (-2,1) (-9223372036854775808,-9223372036854775808) == .overflow
-- contracts95-0328: mh_branch
#guard mhBranch (9223372036854775807,9223372036854775807) (0,0) (-9223372036854775808,9223372036854775807) == .overflow
-- contracts95-0329: mh_branch
#guard mhBranch (9223372036854775807,9223372036854775807) (1,3) (-5,-4) == .reject
-- contracts95-0330: mh_branch
#guard mhBranch (9223372036854775807,9223372036854775807) (9223372036854775807,9223372036854775807) (-2,-2) == .overflow
-- contracts95-0331: mh_branch
#guard mhBranch (9223372036854775807,9223372036854775807) (2,1) (-2,1) == .invalidInterval
-- contracts95-0332: mh_branch
#guard mhBranch (2,1) (-9223372036854775808,-9223372036854775808) (9223372036854775807,9223372036854775807) == .invalidInterval
-- contracts95-0333: mh_branch
#guard mhBranch (2,1) (-9223372036854775808,9223372036854775807) (2,1) == .invalidInterval
-- contracts95-0334: mh_branch
#guard mhBranch (2,1) (-5,-4) (-9223372036854775808,-9223372036854775808) == .invalidInterval
-- contracts95-0335: mh_branch
#guard mhBranch (2,1) (-2,-2) (-9223372036854775808,9223372036854775807) == .invalidInterval
-- contracts95-0336: mh_branch
#guard mhBranch (2,1) (-2,1) (-5,-4) == .invalidInterval
-- contracts95-0337: mh_branch
#guard mhBranch (2,1) (0,0) (-2,-2) == .invalidInterval
-- contracts95-0338: mh_branch
#guard mhBranch (2,1) (1,3) (-2,1) == .invalidInterval
-- contracts95-0339: mh_branch
#guard mhBranch (2,1) (9223372036854775807,9223372036854775807) (0,0) == .invalidInterval
-- contracts95-0340: mh_branch
#guard mhBranch (2,1) (2,1) (1,3) == .invalidInterval
-- contracts95-0341: supplied_tape
#guard firstResolved (resampleAttempt []) [] == none
-- contracts95-0342: supplied_tape
#guard firstResolved (resampleAttempt []) [18446744073709551615] == some (0, .zeroTotal)
-- contracts95-0343: supplied_tape
#guard firstResolved (resampleAttempt []) [18446744073709551615, 18446744073709551615, 0] == some (0, .zeroTotal)
-- contracts95-0344: supplied_tape
#guard firstResolved (resampleAttempt []) [18446744073709551615, 2, 0] == some (0, .zeroTotal)
-- contracts95-0345: supplied_tape
#guard firstResolved (resampleAttempt []) [0, 18446744073709551615] == some (0, .zeroTotal)
-- contracts95-0346: supplied_tape
#guard firstResolved (resampleAttempt []) [18446744073709551614, 18446744073709551615] == some (0, .zeroTotal)
-- contracts95-0347: supplied_tape
#guard firstResolved (resampleAttempt [0]) [] == none
-- contracts95-0348: supplied_tape
#guard firstResolved (resampleAttempt [0]) [18446744073709551615] == some (0, .zeroTotal)
-- contracts95-0349: supplied_tape
#guard firstResolved (resampleAttempt [0]) [18446744073709551615, 18446744073709551615, 0] == some (0, .zeroTotal)
-- contracts95-0350: supplied_tape
#guard firstResolved (resampleAttempt [0]) [18446744073709551615, 2, 0] == some (0, .zeroTotal)
-- contracts95-0351: supplied_tape
#guard firstResolved (resampleAttempt [0]) [0, 18446744073709551615] == some (0, .zeroTotal)
-- contracts95-0352: supplied_tape
#guard firstResolved (resampleAttempt [0]) [18446744073709551614, 18446744073709551615] == some (0, .zeroTotal)
-- contracts95-0353: supplied_tape
#guard firstResolved (resampleAttempt [1]) [] == none
-- contracts95-0354: supplied_tape
#guard firstResolved (resampleAttempt [1]) [18446744073709551615] == some (0, .ancestor 0)
-- contracts95-0355: supplied_tape
#guard firstResolved (resampleAttempt [1]) [18446744073709551615, 18446744073709551615, 0] == some (0, .ancestor 0)
-- contracts95-0356: supplied_tape
#guard firstResolved (resampleAttempt [1]) [18446744073709551615, 2, 0] == some (0, .ancestor 0)
-- contracts95-0357: supplied_tape
#guard firstResolved (resampleAttempt [1]) [0, 18446744073709551615] == some (0, .ancestor 0)
-- contracts95-0358: supplied_tape
#guard firstResolved (resampleAttempt [1]) [18446744073709551614, 18446744073709551615] == some (0, .ancestor 0)
-- contracts95-0359: supplied_tape
#guard firstResolved (resampleAttempt [1, 2]) [] == none
-- contracts95-0360: supplied_tape
#guard firstResolved (resampleAttempt [1, 2]) [18446744073709551615] == none
-- contracts95-0361: supplied_tape
#guard firstResolved (resampleAttempt [1, 2]) [18446744073709551615, 18446744073709551615, 0] == some (2, .ancestor 0)
-- contracts95-0362: supplied_tape
#guard firstResolved (resampleAttempt [1, 2]) [18446744073709551615, 2, 0] == some (1, .ancestor 1)
-- contracts95-0363: supplied_tape
#guard firstResolved (resampleAttempt [1, 2]) [0, 18446744073709551615] == some (0, .ancestor 0)
-- contracts95-0364: supplied_tape
#guard firstResolved (resampleAttempt [1, 2]) [18446744073709551614, 18446744073709551615] == some (0, .ancestor 1)
-- contracts95-0365: supplied_tape
#guard firstResolved (resampleAttempt [0, 2, 0, 3]) [] == none
-- contracts95-0366: supplied_tape
#guard firstResolved (resampleAttempt [0, 2, 0, 3]) [18446744073709551615] == none
-- contracts95-0367: supplied_tape
#guard firstResolved (resampleAttempt [0, 2, 0, 3]) [18446744073709551615, 18446744073709551615, 0] == some (2, .ancestor 1)
-- contracts95-0368: supplied_tape
#guard firstResolved (resampleAttempt [0, 2, 0, 3]) [18446744073709551615, 2, 0] == some (1, .ancestor 3)
-- contracts95-0369: supplied_tape
#guard firstResolved (resampleAttempt [0, 2, 0, 3]) [0, 18446744073709551615] == some (0, .ancestor 1)
-- contracts95-0370: supplied_tape
#guard firstResolved (resampleAttempt [0, 2, 0, 3]) [18446744073709551614, 18446744073709551615] == some (0, .ancestor 3)
-- contracts95-0371: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 2]) [] == none
-- contracts95-0372: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 2]) [18446744073709551615] == some (0, .weightOverflow)
-- contracts95-0373: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 2]) [18446744073709551615, 18446744073709551615, 0] == some (0, .weightOverflow)
-- contracts95-0374: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 2]) [18446744073709551615, 2, 0] == some (0, .weightOverflow)
-- contracts95-0375: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 2]) [0, 18446744073709551615] == some (0, .weightOverflow)
-- contracts95-0376: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 2]) [18446744073709551614, 18446744073709551615] == some (0, .weightOverflow)
-- contracts95-0377: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 1]) [] == none
-- contracts95-0378: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 1]) [18446744073709551615] == some (0, .ancestor 1)
-- contracts95-0379: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 1]) [18446744073709551615, 18446744073709551615, 0] == some (0, .ancestor 1)
-- contracts95-0380: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 1]) [18446744073709551615, 2, 0] == some (0, .ancestor 1)
-- contracts95-0381: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 1]) [0, 18446744073709551615] == some (0, .ancestor 0)
-- contracts95-0382: supplied_tape
#guard firstResolved (resampleAttempt [18446744073709551615, 1]) [18446744073709551614, 18446744073709551615] == some (0, .ancestor 0)
-- contracts95-0383: rank_tree
#guard RankTree.checked (RankTree.leaf 0) 0 == some (none)
-- contracts95-0384: rank_tree
#guard RankTree.checked (RankTree.leaf 0) 1 == some (none)
-- contracts95-0385: rank_tree
#guard RankTree.checked (RankTree.leaf 0) 2 == some (none)
-- contracts95-0386: rank_tree
#guard RankTree.checked (RankTree.leaf 0) 3 == some (none)
-- contracts95-0387: rank_tree
#guard RankTree.checked (RankTree.leaf 0) 4 == some (none)
-- contracts95-0388: rank_tree
#guard RankTree.checked (RankTree.leaf 0) 5 == some (none)
-- contracts95-0389: rank_tree
#guard RankTree.checked (RankTree.leaf 1) 0 == some (some (0))
-- contracts95-0390: rank_tree
#guard RankTree.checked (RankTree.leaf 1) 1 == some (none)
-- contracts95-0391: rank_tree
#guard RankTree.checked (RankTree.leaf 1) 2 == some (none)
-- contracts95-0392: rank_tree
#guard RankTree.checked (RankTree.leaf 1) 3 == some (none)
-- contracts95-0393: rank_tree
#guard RankTree.checked (RankTree.leaf 1) 4 == some (none)
-- contracts95-0394: rank_tree
#guard RankTree.checked (RankTree.leaf 1) 5 == some (none)
-- contracts95-0395: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 0) (RankTree.leaf 0) 0 2) 0 == some (none)
-- contracts95-0396: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 0) (RankTree.leaf 0) 0 2) 1 == some (none)
-- contracts95-0397: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 0) (RankTree.leaf 0) 0 2) 2 == some (none)
-- contracts95-0398: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 0) (RankTree.leaf 0) 0 2) 3 == some (none)
-- contracts95-0399: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 0) (RankTree.leaf 0) 0 2) 4 == some (none)
-- contracts95-0400: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 0) (RankTree.leaf 0) 0 2) 5 == some (none)
-- contracts95-0401: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 0) (RankTree.leaf 0) 1 2) 0 == none
-- contracts95-0402: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 0) (RankTree.leaf 0) 0 3) 0 == none
-- contracts95-0403: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 0) (RankTree.leaf 0) 1 3) 0 == none
-- contracts95-0404: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 2) 2 2) (RankTree.node (RankTree.leaf 0) (RankTree.leaf 3) 3 2) 5 4) 0 == some (some (1))
-- contracts95-0405: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 2) 2 2) (RankTree.node (RankTree.leaf 0) (RankTree.leaf 3) 3 2) 5 4) 1 == some (some (1))
-- contracts95-0406: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 2) 2 2) (RankTree.node (RankTree.leaf 0) (RankTree.leaf 3) 3 2) 5 4) 2 == some (some (3))
-- contracts95-0407: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 2) 2 2) (RankTree.node (RankTree.leaf 0) (RankTree.leaf 3) 3 2) 5 4) 3 == some (some (3))
-- contracts95-0408: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 2) 2 2) (RankTree.node (RankTree.leaf 0) (RankTree.leaf 3) 3 2) 5 4) 4 == some (some (3))
-- contracts95-0409: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 2) 2 2) (RankTree.node (RankTree.leaf 0) (RankTree.leaf 3) 3 2) 5 4) 5 == some (none)
-- contracts95-0410: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 2) 2 2) (RankTree.node (RankTree.leaf 0) (RankTree.leaf 3) 3 2) 6 4) 0 == none
-- contracts95-0411: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 2) 2 2) (RankTree.node (RankTree.leaf 0) (RankTree.leaf 3) 3 2) 5 5) 0 == none
-- contracts95-0412: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 2) 2 2) (RankTree.node (RankTree.leaf 0) (RankTree.leaf 3) 3 2) 6 5) 0 == none
-- contracts95-0413: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 2) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 3 3) 0 == some (some (0))
-- contracts95-0414: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 2) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 3 3) 1 == some (some (0))
-- contracts95-0415: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 2) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 3 3) 2 == some (some (1))
-- contracts95-0416: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 2) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 3 3) 3 == some (none)
-- contracts95-0417: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 2) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 3 3) 4 == some (none)
-- contracts95-0418: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 2) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 3 3) 5 == some (none)
-- contracts95-0419: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 2) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 4 3) 0 == none
-- contracts95-0420: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 2) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 3 4) 0 == none
-- contracts95-0421: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 2) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 4 4) 0 == none
-- contracts95-0422: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 1) 1 2) (RankTree.node (RankTree.leaf 0) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 1 3) 2 5) 0 == some (some (1))
-- contracts95-0423: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 1) 1 2) (RankTree.node (RankTree.leaf 0) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 1 3) 2 5) 1 == some (some (3))
-- contracts95-0424: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 1) 1 2) (RankTree.node (RankTree.leaf 0) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 1 3) 2 5) 2 == some (none)
-- contracts95-0425: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 1) 1 2) (RankTree.node (RankTree.leaf 0) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 1 3) 2 5) 3 == some (none)
-- contracts95-0426: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 1) 1 2) (RankTree.node (RankTree.leaf 0) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 1 3) 2 5) 4 == some (none)
-- contracts95-0427: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 1) 1 2) (RankTree.node (RankTree.leaf 0) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 1 3) 2 5) 5 == some (none)
-- contracts95-0428: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 1) 1 2) (RankTree.node (RankTree.leaf 0) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 1 3) 3 5) 0 == none
-- contracts95-0429: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 1) 1 2) (RankTree.node (RankTree.leaf 0) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 1 3) 2 6) 0 == none
-- contracts95-0430: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 0) (RankTree.leaf 1) 1 2) (RankTree.node (RankTree.leaf 0) (RankTree.node (RankTree.leaf 1) (RankTree.leaf 0) 1 2) 1 3) 3 6) 0 == none
-- contracts95-0431: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551616 2) 0 == some (some (0))
-- contracts95-0432: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551616 2) 1 == some (some (0))
-- contracts95-0433: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551616 2) 2 == some (some (0))
-- contracts95-0434: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551616 2) 3 == some (some (0))
-- contracts95-0435: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551616 2) 4 == some (some (0))
-- contracts95-0436: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551616 2) 5 == some (some (0))
-- contracts95-0437: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551616 2) 18446744073709551615 == some (some (1))
-- contracts95-0438: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551616 2) 18446744073709551616 == some (none)
-- contracts95-0439: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551617 2) 0 == none
-- contracts95-0440: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551616 3) 0 == none
-- contracts95-0441: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 1) 18446744073709551617 3) 0 == none
-- contracts95-0442: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551617 2) 0 == some (some (0))
-- contracts95-0443: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551617 2) 1 == some (some (0))
-- contracts95-0444: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551617 2) 2 == some (some (0))
-- contracts95-0445: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551617 2) 3 == some (some (0))
-- contracts95-0446: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551617 2) 4 == some (some (0))
-- contracts95-0447: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551617 2) 5 == some (some (0))
-- contracts95-0448: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551617 2) 18446744073709551616 == some (some (1))
-- contracts95-0449: rank_tree
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551617 2) 18446744073709551617 == some (none)
-- contracts95-0450: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551618 2) 0 == none
-- contracts95-0451: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551617 3) 0 == none
-- contracts95-0452: rank_tree_corrupt
#guard RankTree.checked (RankTree.node (RankTree.leaf 18446744073709551615) (RankTree.leaf 2) 18446744073709551618 3) 0 == none
-- contracts95-0453: rank_tree_corrupt_nested
#guard RankTree.checked (RankTree.node (RankTree.node (RankTree.leaf 1) (RankTree.leaf 2) 3 3) (RankTree.leaf 4) 7 4) 0 == none
-- contracts95-0454: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 0 == ((0 : ℚ) / 1)
-- contracts95-0455: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 1 == ((0 : ℚ) / 1)
-- contracts95-0456: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 3 == ((0 : ℚ) / 1)
-- contracts95-0457: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 8 == ((0 : ℚ) / 1)
-- contracts95-0458: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 0 == ((1 : ℚ) / 3)
-- contracts95-0459: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 1 == ((0 : ℚ) / 1)
-- contracts95-0460: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 3 == ((0 : ℚ) / 1)
-- contracts95-0461: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 8 == ((0 : ℚ) / 1)
-- contracts95-0462: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 0 == ((0 : ℚ) / 1)
-- contracts95-0463: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 1 == ((1 : ℚ) / 16)
-- contracts95-0464: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 3 == ((1 : ℚ) / 16)
-- contracts95-0465: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 8 == ((1 : ℚ) / 16)
-- contracts95-0466: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 0 == ((1 : ℚ) / 3)
-- contracts95-0467: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 1 == ((1 : ℚ) / 16)
-- contracts95-0468: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 3 == ((1 : ℚ) / 16)
-- contracts95-0469: affine_budget
#guard affineBudget ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 8 == ((1 : ℚ) / 16)
-- contracts95-0470: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 0 == ((0 : ℚ) / 1)
-- contracts95-0471: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 1 == ((0 : ℚ) / 1)
-- contracts95-0472: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 3 == ((0 : ℚ) / 1)
-- contracts95-0473: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 8 == ((0 : ℚ) / 1)
-- contracts95-0474: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 0 == ((1 : ℚ) / 3)
-- contracts95-0475: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 1 == ((1 : ℚ) / 6)
-- contracts95-0476: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 3 == ((1 : ℚ) / 24)
-- contracts95-0477: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 8 == ((1 : ℚ) / 768)
-- contracts95-0478: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 0 == ((0 : ℚ) / 1)
-- contracts95-0479: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 1 == ((1 : ℚ) / 16)
-- contracts95-0480: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 3 == ((7 : ℚ) / 64)
-- contracts95-0481: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 8 == ((255 : ℚ) / 2048)
-- contracts95-0482: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 0 == ((1 : ℚ) / 3)
-- contracts95-0483: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 1 == ((11 : ℚ) / 48)
-- contracts95-0484: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 3 == ((29 : ℚ) / 192)
-- contracts95-0485: affine_budget
#guard affineBudget ((1 : ℚ) / 2) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 8 == ((773 : ℚ) / 6144)
-- contracts95-0486: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 0 == ((0 : ℚ) / 1)
-- contracts95-0487: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 1 == ((0 : ℚ) / 1)
-- contracts95-0488: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 3 == ((0 : ℚ) / 1)
-- contracts95-0489: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 8 == ((0 : ℚ) / 1)
-- contracts95-0490: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 0 == ((1 : ℚ) / 3)
-- contracts95-0491: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 1 == ((1 : ℚ) / 3)
-- contracts95-0492: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 3 == ((1 : ℚ) / 3)
-- contracts95-0493: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 8 == ((1 : ℚ) / 3)
-- contracts95-0494: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 0 == ((0 : ℚ) / 1)
-- contracts95-0495: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 1 == ((1 : ℚ) / 16)
-- contracts95-0496: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 3 == ((3 : ℚ) / 16)
-- contracts95-0497: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 8 == ((1 : ℚ) / 2)
-- contracts95-0498: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 0 == ((1 : ℚ) / 3)
-- contracts95-0499: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 1 == ((19 : ℚ) / 48)
-- contracts95-0500: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 3 == ((25 : ℚ) / 48)
-- contracts95-0501: affine_budget
#guard affineBudget ((1 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 8 == ((5 : ℚ) / 6)
-- contracts95-0502: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 0 == ((0 : ℚ) / 1)
-- contracts95-0503: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 1 == ((0 : ℚ) / 1)
-- contracts95-0504: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 3 == ((0 : ℚ) / 1)
-- contracts95-0505: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) 8 == ((0 : ℚ) / 1)
-- contracts95-0506: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 0 == ((1 : ℚ) / 3)
-- contracts95-0507: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 1 == ((1 : ℚ) / 2)
-- contracts95-0508: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 3 == ((9 : ℚ) / 8)
-- contracts95-0509: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 3) 8 == ((2187 : ℚ) / 256)
-- contracts95-0510: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 0 == ((0 : ℚ) / 1)
-- contracts95-0511: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 1 == ((1 : ℚ) / 16)
-- contracts95-0512: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 3 == ((19 : ℚ) / 64)
-- contracts95-0513: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((1 : ℚ) / 16) ((0 : ℚ) / 1) 8 == ((6305 : ℚ) / 2048)
-- contracts95-0514: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 0 == ((1 : ℚ) / 3)
-- contracts95-0515: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 1 == ((9 : ℚ) / 16)
-- contracts95-0516: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 3 == ((91 : ℚ) / 64)
-- contracts95-0517: affine_budget
#guard affineBudget ((3 : ℚ) / 2) ((1 : ℚ) / 16) ((1 : ℚ) / 3) 8 == ((23801 : ℚ) / 2048)
-- contracts95-0518: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 0 == ((0 : ℚ) / 1)
-- contracts95-0519: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 1 == ((0 : ℚ) / 1)
-- contracts95-0520: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 4 == ((0 : ℚ) / 1)
-- contracts95-0521: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 6 == ((0 : ℚ) / 1)
-- contracts95-0522: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 0 == ((0 : ℚ) / 1)
-- contracts95-0523: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 1 == ((1 : ℚ) / 16)
-- contracts95-0524: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 4 == ((1 : ℚ) / 4)
-- contracts95-0525: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 6 == ((3 : ℚ) / 8)
-- contracts95-0526: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 0 == ((2 : ℚ) / 7)
-- contracts95-0527: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 1 == ((0 : ℚ) / 1)
-- contracts95-0528: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 4 == ((0 : ℚ) / 1)
-- contracts95-0529: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 6 == ((0 : ℚ) / 1)
-- contracts95-0530: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 0 == ((2 : ℚ) / 7)
-- contracts95-0531: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 1 == ((1 : ℚ) / 16)
-- contracts95-0532: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 4 == ((1 : ℚ) / 4)
-- contracts95-0533: varying_budget
#guard varyingBudget ((0 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 6 == ((3 : ℚ) / 8)
-- contracts95-0534: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 0 == ((0 : ℚ) / 1)
-- contracts95-0535: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 1 == ((0 : ℚ) / 1)
-- contracts95-0536: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 4 == ((0 : ℚ) / 1)
-- contracts95-0537: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 6 == ((0 : ℚ) / 1)
-- contracts95-0538: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 0 == ((0 : ℚ) / 1)
-- contracts95-0539: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 1 == ((1 : ℚ) / 16)
-- contracts95-0540: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 4 == ((71 : ℚ) / 216)
-- contracts95-0541: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 6 == ((2005 : ℚ) / 3888)
-- contracts95-0542: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 0 == ((2 : ℚ) / 7)
-- contracts95-0543: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 1 == ((2 : ℚ) / 21)
-- contracts95-0544: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 4 == ((2 : ℚ) / 567)
-- contracts95-0545: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 6 == ((2 : ℚ) / 5103)
-- contracts95-0546: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 0 == ((2 : ℚ) / 7)
-- contracts95-0547: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 1 == ((53 : ℚ) / 336)
-- contracts95-0548: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 4 == ((1507 : ℚ) / 4536)
-- contracts95-0549: varying_budget
#guard varyingBudget ((1 : ℚ) / 3) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 6 == ((42137 : ℚ) / 81648)
-- contracts95-0550: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 0 == ((0 : ℚ) / 1)
-- contracts95-0551: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 1 == ((0 : ℚ) / 1)
-- contracts95-0552: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 4 == ((0 : ℚ) / 1)
-- contracts95-0553: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 6 == ((0 : ℚ) / 1)
-- contracts95-0554: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 0 == ((0 : ℚ) / 1)
-- contracts95-0555: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 1 == ((1 : ℚ) / 16)
-- contracts95-0556: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 4 == ((5 : ℚ) / 8)
-- contracts95-0557: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 6 == ((21 : ℚ) / 16)
-- contracts95-0558: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 0 == ((2 : ℚ) / 7)
-- contracts95-0559: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 1 == ((2 : ℚ) / 7)
-- contracts95-0560: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 4 == ((2 : ℚ) / 7)
-- contracts95-0561: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 6 == ((2 : ℚ) / 7)
-- contracts95-0562: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 0 == ((2 : ℚ) / 7)
-- contracts95-0563: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 1 == ((39 : ℚ) / 112)
-- contracts95-0564: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 4 == ((51 : ℚ) / 56)
-- contracts95-0565: varying_budget
#guard varyingBudget ((1 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 6 == ((179 : ℚ) / 112)
-- contracts95-0566: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 0 == ((0 : ℚ) / 1)
-- contracts95-0567: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 1 == ((0 : ℚ) / 1)
-- contracts95-0568: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 4 == ((0 : ℚ) / 1)
-- contracts95-0569: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 6 == ((0 : ℚ) / 1)
-- contracts95-0570: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 0 == ((0 : ℚ) / 1)
-- contracts95-0571: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 1 == ((1 : ℚ) / 16)
-- contracts95-0572: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 4 == ((13 : ℚ) / 8)
-- contracts95-0573: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((0 : ℚ) / 1) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 6 == ((15 : ℚ) / 2)
-- contracts95-0574: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 0 == ((2 : ℚ) / 7)
-- contracts95-0575: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 1 == ((4 : ℚ) / 7)
-- contracts95-0576: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 4 == ((32 : ℚ) / 7)
-- contracts95-0577: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((0 : ℚ) / 1) * ((k : ℚ)+1)) 6 == ((128 : ℚ) / 7)
-- contracts95-0578: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 0 == ((2 : ℚ) / 7)
-- contracts95-0579: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 1 == ((71 : ℚ) / 112)
-- contracts95-0580: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 4 == ((347 : ℚ) / 56)
-- contracts95-0581: varying_budget
#guard varyingBudget ((2 : ℚ) / 1) ((2 : ℚ) / 7) (fun k => ((1 : ℚ) / 16) * ((k : ℚ)+1)) 6 == ((361 : ℚ) / 14)
-- contracts95-0582: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0583: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0584: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0585: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0586: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((37 : ℚ) / 160),((2 : ℚ) / 7))
-- contracts95-0587: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((13 : ℚ) / 40),((2 : ℚ) / 7))
-- contracts95-0588: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0589: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((1 : ℚ) / 5),((23 : ℚ) / 56))
-- contracts95-0590: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((1 : ℚ) / 5),((11 : ℚ) / 14))
-- contracts95-0591: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0592: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((37 : ℚ) / 160),((23 : ℚ) / 56))
-- contracts95-0593: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((13 : ℚ) / 40),((11 : ℚ) / 14))
-- contracts95-0594: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0595: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((41 : ℚ) / 105),((2 : ℚ) / 7))
-- contracts95-0596: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((101 : ℚ) / 105),((2 : ℚ) / 7))
-- contracts95-0597: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0598: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((1417 : ℚ) / 3360),((2 : ℚ) / 7))
-- contracts95-0599: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((913 : ℚ) / 840),((2 : ℚ) / 7))
-- contracts95-0600: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0601: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((121 : ℚ) / 280),((23 : ℚ) / 56))
-- contracts95-0602: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((57 : ℚ) / 35),((11 : ℚ) / 14))
-- contracts95-0603: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0604: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((519 : ℚ) / 1120),((23 : ℚ) / 56))
-- contracts95-0605: phase_budget
#guard phaseBudgets ((0 : ℚ) / 1) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((491 : ℚ) / 280),((11 : ℚ) / 14))
-- contracts95-0606: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0607: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((1 : ℚ) / 5),((17 : ℚ) / 35))
-- contracts95-0608: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((1 : ℚ) / 5),((38 : ℚ) / 35))
-- contracts95-0609: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0610: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((37 : ℚ) / 160),((1123 : ℚ) / 2240))
-- contracts95-0611: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((13 : ℚ) / 40),((187 : ℚ) / 140))
-- contracts95-0612: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0613: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((1 : ℚ) / 5),((171 : ℚ) / 280))
-- contracts95-0614: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((1 : ℚ) / 5),((111 : ℚ) / 70))
-- contracts95-0615: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0616: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((37 : ℚ) / 160),((1403 : ℚ) / 2240))
-- contracts95-0617: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((0 : ℚ) / 1) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((13 : ℚ) / 40),((257 : ℚ) / 140))
-- contracts95-0618: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0619: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((16 : ℚ) / 35),((43 : ℚ) / 70))
-- contracts95-0620: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((4733 : ℚ) / 945),((6262 : ℚ) / 945))
-- contracts95-0621: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0622: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((547 : ℚ) / 1120),((1411 : ℚ) / 2240))
-- contracts95-0623: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((0 : ℚ) / 1) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((10271 : ℚ) / 1890),((6752 : ℚ) / 945))
-- contracts95-0624: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0625: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((419 : ℚ) / 840),((1277 : ℚ) / 1680))
-- contracts95-0626: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((0 : ℚ) / 1) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((18119 : ℚ) / 2835),((24421 : ℚ) / 2835))
-- contracts95-0627: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 0 == (((1 : ℚ) / 5),((2 : ℚ) / 7))
-- contracts95-0628: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 1 == (((1781 : ℚ) / 3360),((5213 : ℚ) / 6720))
-- contracts95-0629: phase_budget
#guard phaseBudgets ((1 : ℚ) / 2) ((2 : ℚ) / 3) ((1 : ℚ) / 16) ((1 : ℚ) / 32) (((1 : ℚ) / 5),((2 : ℚ) / 7)) 4 == (((38653 : ℚ) / 5670),((25891 : ℚ) / 2835))

end AxiomInfer.L4Campaign.Round95

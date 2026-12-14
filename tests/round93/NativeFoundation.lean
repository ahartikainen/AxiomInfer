import AxiomInferNativeReference.Foundation

-- Generated independent exact-integer conformance fixtures.
namespace AxiomInfer.NativeReference.Round93
open AxiomInfer.NativeReference AxiomInfer.Execution

-- native93-0001: add64
#guard add64 (-9223372036854775808) (-9223372036854775808) == none
-- native93-0002: add64
#guard add64 (-9223372036854775808) (-9223372036854775807) == none
-- native93-0003: add64
#guard add64 (-9223372036854775808) (-2) == none
-- native93-0004: add64
#guard add64 (-9223372036854775808) (-1) == none
-- native93-0005: add64
#guard add64 (-9223372036854775808) (0) == some (-9223372036854775808)
-- native93-0006: add64
#guard add64 (-9223372036854775808) (1) == some (-9223372036854775807)
-- native93-0007: add64
#guard add64 (-9223372036854775808) (2) == some (-9223372036854775806)
-- native93-0008: add64
#guard add64 (-9223372036854775808) (9223372036854775806) == some (-2)
-- native93-0009: add64
#guard add64 (-9223372036854775808) (9223372036854775807) == some (-1)
-- native93-0010: add64
#guard add64 (-9223372036854775807) (-9223372036854775808) == none
-- native93-0011: add64
#guard add64 (-9223372036854775807) (-9223372036854775807) == none
-- native93-0012: add64
#guard add64 (-9223372036854775807) (-2) == none
-- native93-0013: add64
#guard add64 (-9223372036854775807) (-1) == some (-9223372036854775808)
-- native93-0014: add64
#guard add64 (-9223372036854775807) (0) == some (-9223372036854775807)
-- native93-0015: add64
#guard add64 (-9223372036854775807) (1) == some (-9223372036854775806)
-- native93-0016: add64
#guard add64 (-9223372036854775807) (2) == some (-9223372036854775805)
-- native93-0017: add64
#guard add64 (-9223372036854775807) (9223372036854775806) == some (-1)
-- native93-0018: add64
#guard add64 (-9223372036854775807) (9223372036854775807) == some (0)
-- native93-0019: add64
#guard add64 (-2) (-9223372036854775808) == none
-- native93-0020: add64
#guard add64 (-2) (-9223372036854775807) == none
-- native93-0021: add64
#guard add64 (-2) (-2) == some (-4)
-- native93-0022: add64
#guard add64 (-2) (-1) == some (-3)
-- native93-0023: add64
#guard add64 (-2) (0) == some (-2)
-- native93-0024: add64
#guard add64 (-2) (1) == some (-1)
-- native93-0025: add64
#guard add64 (-2) (2) == some (0)
-- native93-0026: add64
#guard add64 (-2) (9223372036854775806) == some (9223372036854775804)
-- native93-0027: add64
#guard add64 (-2) (9223372036854775807) == some (9223372036854775805)
-- native93-0028: add64
#guard add64 (-1) (-9223372036854775808) == none
-- native93-0029: add64
#guard add64 (-1) (-9223372036854775807) == some (-9223372036854775808)
-- native93-0030: add64
#guard add64 (-1) (-2) == some (-3)
-- native93-0031: add64
#guard add64 (-1) (-1) == some (-2)
-- native93-0032: add64
#guard add64 (-1) (0) == some (-1)
-- native93-0033: add64
#guard add64 (-1) (1) == some (0)
-- native93-0034: add64
#guard add64 (-1) (2) == some (1)
-- native93-0035: add64
#guard add64 (-1) (9223372036854775806) == some (9223372036854775805)
-- native93-0036: add64
#guard add64 (-1) (9223372036854775807) == some (9223372036854775806)
-- native93-0037: add64
#guard add64 (0) (-9223372036854775808) == some (-9223372036854775808)
-- native93-0038: add64
#guard add64 (0) (-9223372036854775807) == some (-9223372036854775807)
-- native93-0039: add64
#guard add64 (0) (-2) == some (-2)
-- native93-0040: add64
#guard add64 (0) (-1) == some (-1)
-- native93-0041: add64
#guard add64 (0) (0) == some (0)
-- native93-0042: add64
#guard add64 (0) (1) == some (1)
-- native93-0043: add64
#guard add64 (0) (2) == some (2)
-- native93-0044: add64
#guard add64 (0) (9223372036854775806) == some (9223372036854775806)
-- native93-0045: add64
#guard add64 (0) (9223372036854775807) == some (9223372036854775807)
-- native93-0046: add64
#guard add64 (1) (-9223372036854775808) == some (-9223372036854775807)
-- native93-0047: add64
#guard add64 (1) (-9223372036854775807) == some (-9223372036854775806)
-- native93-0048: add64
#guard add64 (1) (-2) == some (-1)
-- native93-0049: add64
#guard add64 (1) (-1) == some (0)
-- native93-0050: add64
#guard add64 (1) (0) == some (1)
-- native93-0051: add64
#guard add64 (1) (1) == some (2)
-- native93-0052: add64
#guard add64 (1) (2) == some (3)
-- native93-0053: add64
#guard add64 (1) (9223372036854775806) == some (9223372036854775807)
-- native93-0054: add64
#guard add64 (1) (9223372036854775807) == none
-- native93-0055: add64
#guard add64 (2) (-9223372036854775808) == some (-9223372036854775806)
-- native93-0056: add64
#guard add64 (2) (-9223372036854775807) == some (-9223372036854775805)
-- native93-0057: add64
#guard add64 (2) (-2) == some (0)
-- native93-0058: add64
#guard add64 (2) (-1) == some (1)
-- native93-0059: add64
#guard add64 (2) (0) == some (2)
-- native93-0060: add64
#guard add64 (2) (1) == some (3)
-- native93-0061: add64
#guard add64 (2) (2) == some (4)
-- native93-0062: add64
#guard add64 (2) (9223372036854775806) == none
-- native93-0063: add64
#guard add64 (2) (9223372036854775807) == none
-- native93-0064: add64
#guard add64 (9223372036854775806) (-9223372036854775808) == some (-2)
-- native93-0065: add64
#guard add64 (9223372036854775806) (-9223372036854775807) == some (-1)
-- native93-0066: add64
#guard add64 (9223372036854775806) (-2) == some (9223372036854775804)
-- native93-0067: add64
#guard add64 (9223372036854775806) (-1) == some (9223372036854775805)
-- native93-0068: add64
#guard add64 (9223372036854775806) (0) == some (9223372036854775806)
-- native93-0069: add64
#guard add64 (9223372036854775806) (1) == some (9223372036854775807)
-- native93-0070: add64
#guard add64 (9223372036854775806) (2) == none
-- native93-0071: add64
#guard add64 (9223372036854775806) (9223372036854775806) == none
-- native93-0072: add64
#guard add64 (9223372036854775806) (9223372036854775807) == none
-- native93-0073: add64
#guard add64 (9223372036854775807) (-9223372036854775808) == some (-1)
-- native93-0074: add64
#guard add64 (9223372036854775807) (-9223372036854775807) == some (0)
-- native93-0075: add64
#guard add64 (9223372036854775807) (-2) == some (9223372036854775805)
-- native93-0076: add64
#guard add64 (9223372036854775807) (-1) == some (9223372036854775806)
-- native93-0077: add64
#guard add64 (9223372036854775807) (0) == some (9223372036854775807)
-- native93-0078: add64
#guard add64 (9223372036854775807) (1) == none
-- native93-0079: add64
#guard add64 (9223372036854775807) (2) == none
-- native93-0080: add64
#guard add64 (9223372036854775807) (9223372036854775806) == none
-- native93-0081: add64
#guard add64 (9223372036854775807) (9223372036854775807) == none
-- native93-0082: sub64
#guard sub64 (-9223372036854775808) (-9223372036854775808) == some (0)
-- native93-0083: sub64
#guard sub64 (-9223372036854775808) (-9223372036854775807) == some (-1)
-- native93-0084: sub64
#guard sub64 (-9223372036854775808) (-2) == some (-9223372036854775806)
-- native93-0085: sub64
#guard sub64 (-9223372036854775808) (-1) == some (-9223372036854775807)
-- native93-0086: sub64
#guard sub64 (-9223372036854775808) (0) == some (-9223372036854775808)
-- native93-0087: sub64
#guard sub64 (-9223372036854775808) (1) == none
-- native93-0088: sub64
#guard sub64 (-9223372036854775808) (2) == none
-- native93-0089: sub64
#guard sub64 (-9223372036854775808) (9223372036854775806) == none
-- native93-0090: sub64
#guard sub64 (-9223372036854775808) (9223372036854775807) == none
-- native93-0091: sub64
#guard sub64 (-9223372036854775807) (-9223372036854775808) == some (1)
-- native93-0092: sub64
#guard sub64 (-9223372036854775807) (-9223372036854775807) == some (0)
-- native93-0093: sub64
#guard sub64 (-9223372036854775807) (-2) == some (-9223372036854775805)
-- native93-0094: sub64
#guard sub64 (-9223372036854775807) (-1) == some (-9223372036854775806)
-- native93-0095: sub64
#guard sub64 (-9223372036854775807) (0) == some (-9223372036854775807)
-- native93-0096: sub64
#guard sub64 (-9223372036854775807) (1) == some (-9223372036854775808)
-- native93-0097: sub64
#guard sub64 (-9223372036854775807) (2) == none
-- native93-0098: sub64
#guard sub64 (-9223372036854775807) (9223372036854775806) == none
-- native93-0099: sub64
#guard sub64 (-9223372036854775807) (9223372036854775807) == none
-- native93-0100: sub64
#guard sub64 (-2) (-9223372036854775808) == some (9223372036854775806)
-- native93-0101: sub64
#guard sub64 (-2) (-9223372036854775807) == some (9223372036854775805)
-- native93-0102: sub64
#guard sub64 (-2) (-2) == some (0)
-- native93-0103: sub64
#guard sub64 (-2) (-1) == some (-1)
-- native93-0104: sub64
#guard sub64 (-2) (0) == some (-2)
-- native93-0105: sub64
#guard sub64 (-2) (1) == some (-3)
-- native93-0106: sub64
#guard sub64 (-2) (2) == some (-4)
-- native93-0107: sub64
#guard sub64 (-2) (9223372036854775806) == some (-9223372036854775808)
-- native93-0108: sub64
#guard sub64 (-2) (9223372036854775807) == none
-- native93-0109: sub64
#guard sub64 (-1) (-9223372036854775808) == some (9223372036854775807)
-- native93-0110: sub64
#guard sub64 (-1) (-9223372036854775807) == some (9223372036854775806)
-- native93-0111: sub64
#guard sub64 (-1) (-2) == some (1)
-- native93-0112: sub64
#guard sub64 (-1) (-1) == some (0)
-- native93-0113: sub64
#guard sub64 (-1) (0) == some (-1)
-- native93-0114: sub64
#guard sub64 (-1) (1) == some (-2)
-- native93-0115: sub64
#guard sub64 (-1) (2) == some (-3)
-- native93-0116: sub64
#guard sub64 (-1) (9223372036854775806) == some (-9223372036854775807)
-- native93-0117: sub64
#guard sub64 (-1) (9223372036854775807) == some (-9223372036854775808)
-- native93-0118: sub64
#guard sub64 (0) (-9223372036854775808) == none
-- native93-0119: sub64
#guard sub64 (0) (-9223372036854775807) == some (9223372036854775807)
-- native93-0120: sub64
#guard sub64 (0) (-2) == some (2)
-- native93-0121: sub64
#guard sub64 (0) (-1) == some (1)
-- native93-0122: sub64
#guard sub64 (0) (0) == some (0)
-- native93-0123: sub64
#guard sub64 (0) (1) == some (-1)
-- native93-0124: sub64
#guard sub64 (0) (2) == some (-2)
-- native93-0125: sub64
#guard sub64 (0) (9223372036854775806) == some (-9223372036854775806)
-- native93-0126: sub64
#guard sub64 (0) (9223372036854775807) == some (-9223372036854775807)
-- native93-0127: sub64
#guard sub64 (1) (-9223372036854775808) == none
-- native93-0128: sub64
#guard sub64 (1) (-9223372036854775807) == none
-- native93-0129: sub64
#guard sub64 (1) (-2) == some (3)
-- native93-0130: sub64
#guard sub64 (1) (-1) == some (2)
-- native93-0131: sub64
#guard sub64 (1) (0) == some (1)
-- native93-0132: sub64
#guard sub64 (1) (1) == some (0)
-- native93-0133: sub64
#guard sub64 (1) (2) == some (-1)
-- native93-0134: sub64
#guard sub64 (1) (9223372036854775806) == some (-9223372036854775805)
-- native93-0135: sub64
#guard sub64 (1) (9223372036854775807) == some (-9223372036854775806)
-- native93-0136: sub64
#guard sub64 (2) (-9223372036854775808) == none
-- native93-0137: sub64
#guard sub64 (2) (-9223372036854775807) == none
-- native93-0138: sub64
#guard sub64 (2) (-2) == some (4)
-- native93-0139: sub64
#guard sub64 (2) (-1) == some (3)
-- native93-0140: sub64
#guard sub64 (2) (0) == some (2)
-- native93-0141: sub64
#guard sub64 (2) (1) == some (1)
-- native93-0142: sub64
#guard sub64 (2) (2) == some (0)
-- native93-0143: sub64
#guard sub64 (2) (9223372036854775806) == some (-9223372036854775804)
-- native93-0144: sub64
#guard sub64 (2) (9223372036854775807) == some (-9223372036854775805)
-- native93-0145: sub64
#guard sub64 (9223372036854775806) (-9223372036854775808) == none
-- native93-0146: sub64
#guard sub64 (9223372036854775806) (-9223372036854775807) == none
-- native93-0147: sub64
#guard sub64 (9223372036854775806) (-2) == none
-- native93-0148: sub64
#guard sub64 (9223372036854775806) (-1) == some (9223372036854775807)
-- native93-0149: sub64
#guard sub64 (9223372036854775806) (0) == some (9223372036854775806)
-- native93-0150: sub64
#guard sub64 (9223372036854775806) (1) == some (9223372036854775805)
-- native93-0151: sub64
#guard sub64 (9223372036854775806) (2) == some (9223372036854775804)
-- native93-0152: sub64
#guard sub64 (9223372036854775806) (9223372036854775806) == some (0)
-- native93-0153: sub64
#guard sub64 (9223372036854775806) (9223372036854775807) == some (-1)
-- native93-0154: sub64
#guard sub64 (9223372036854775807) (-9223372036854775808) == none
-- native93-0155: sub64
#guard sub64 (9223372036854775807) (-9223372036854775807) == none
-- native93-0156: sub64
#guard sub64 (9223372036854775807) (-2) == none
-- native93-0157: sub64
#guard sub64 (9223372036854775807) (-1) == none
-- native93-0158: sub64
#guard sub64 (9223372036854775807) (0) == some (9223372036854775807)
-- native93-0159: sub64
#guard sub64 (9223372036854775807) (1) == some (9223372036854775806)
-- native93-0160: sub64
#guard sub64 (9223372036854775807) (2) == some (9223372036854775805)
-- native93-0161: sub64
#guard sub64 (9223372036854775807) (9223372036854775806) == some (1)
-- native93-0162: sub64
#guard sub64 (9223372036854775807) (9223372036854775807) == some (0)
-- native93-0163: mul64
#guard mul64 (-9223372036854775808) (-9223372036854775808) == none
-- native93-0164: mul64
#guard mul64 (-9223372036854775808) (-9223372036854775807) == none
-- native93-0165: mul64
#guard mul64 (-9223372036854775808) (-2) == none
-- native93-0166: mul64
#guard mul64 (-9223372036854775808) (-1) == none
-- native93-0167: mul64
#guard mul64 (-9223372036854775808) (0) == some (0)
-- native93-0168: mul64
#guard mul64 (-9223372036854775808) (1) == some (-9223372036854775808)
-- native93-0169: mul64
#guard mul64 (-9223372036854775808) (2) == none
-- native93-0170: mul64
#guard mul64 (-9223372036854775808) (9223372036854775806) == none
-- native93-0171: mul64
#guard mul64 (-9223372036854775808) (9223372036854775807) == none
-- native93-0172: mul64
#guard mul64 (-9223372036854775807) (-9223372036854775808) == none
-- native93-0173: mul64
#guard mul64 (-9223372036854775807) (-9223372036854775807) == none
-- native93-0174: mul64
#guard mul64 (-9223372036854775807) (-2) == none
-- native93-0175: mul64
#guard mul64 (-9223372036854775807) (-1) == some (9223372036854775807)
-- native93-0176: mul64
#guard mul64 (-9223372036854775807) (0) == some (0)
-- native93-0177: mul64
#guard mul64 (-9223372036854775807) (1) == some (-9223372036854775807)
-- native93-0178: mul64
#guard mul64 (-9223372036854775807) (2) == none
-- native93-0179: mul64
#guard mul64 (-9223372036854775807) (9223372036854775806) == none
-- native93-0180: mul64
#guard mul64 (-9223372036854775807) (9223372036854775807) == none
-- native93-0181: mul64
#guard mul64 (-2) (-9223372036854775808) == none
-- native93-0182: mul64
#guard mul64 (-2) (-9223372036854775807) == none
-- native93-0183: mul64
#guard mul64 (-2) (-2) == some (4)
-- native93-0184: mul64
#guard mul64 (-2) (-1) == some (2)
-- native93-0185: mul64
#guard mul64 (-2) (0) == some (0)
-- native93-0186: mul64
#guard mul64 (-2) (1) == some (-2)
-- native93-0187: mul64
#guard mul64 (-2) (2) == some (-4)
-- native93-0188: mul64
#guard mul64 (-2) (9223372036854775806) == none
-- native93-0189: mul64
#guard mul64 (-2) (9223372036854775807) == none
-- native93-0190: mul64
#guard mul64 (-1) (-9223372036854775808) == none
-- native93-0191: mul64
#guard mul64 (-1) (-9223372036854775807) == some (9223372036854775807)
-- native93-0192: mul64
#guard mul64 (-1) (-2) == some (2)
-- native93-0193: mul64
#guard mul64 (-1) (-1) == some (1)
-- native93-0194: mul64
#guard mul64 (-1) (0) == some (0)
-- native93-0195: mul64
#guard mul64 (-1) (1) == some (-1)
-- native93-0196: mul64
#guard mul64 (-1) (2) == some (-2)
-- native93-0197: mul64
#guard mul64 (-1) (9223372036854775806) == some (-9223372036854775806)
-- native93-0198: mul64
#guard mul64 (-1) (9223372036854775807) == some (-9223372036854775807)
-- native93-0199: mul64
#guard mul64 (0) (-9223372036854775808) == some (0)
-- native93-0200: mul64
#guard mul64 (0) (-9223372036854775807) == some (0)
-- native93-0201: mul64
#guard mul64 (0) (-2) == some (0)
-- native93-0202: mul64
#guard mul64 (0) (-1) == some (0)
-- native93-0203: mul64
#guard mul64 (0) (0) == some (0)
-- native93-0204: mul64
#guard mul64 (0) (1) == some (0)
-- native93-0205: mul64
#guard mul64 (0) (2) == some (0)
-- native93-0206: mul64
#guard mul64 (0) (9223372036854775806) == some (0)
-- native93-0207: mul64
#guard mul64 (0) (9223372036854775807) == some (0)
-- native93-0208: mul64
#guard mul64 (1) (-9223372036854775808) == some (-9223372036854775808)
-- native93-0209: mul64
#guard mul64 (1) (-9223372036854775807) == some (-9223372036854775807)
-- native93-0210: mul64
#guard mul64 (1) (-2) == some (-2)
-- native93-0211: mul64
#guard mul64 (1) (-1) == some (-1)
-- native93-0212: mul64
#guard mul64 (1) (0) == some (0)
-- native93-0213: mul64
#guard mul64 (1) (1) == some (1)
-- native93-0214: mul64
#guard mul64 (1) (2) == some (2)
-- native93-0215: mul64
#guard mul64 (1) (9223372036854775806) == some (9223372036854775806)
-- native93-0216: mul64
#guard mul64 (1) (9223372036854775807) == some (9223372036854775807)
-- native93-0217: mul64
#guard mul64 (2) (-9223372036854775808) == none
-- native93-0218: mul64
#guard mul64 (2) (-9223372036854775807) == none
-- native93-0219: mul64
#guard mul64 (2) (-2) == some (-4)
-- native93-0220: mul64
#guard mul64 (2) (-1) == some (-2)
-- native93-0221: mul64
#guard mul64 (2) (0) == some (0)
-- native93-0222: mul64
#guard mul64 (2) (1) == some (2)
-- native93-0223: mul64
#guard mul64 (2) (2) == some (4)
-- native93-0224: mul64
#guard mul64 (2) (9223372036854775806) == none
-- native93-0225: mul64
#guard mul64 (2) (9223372036854775807) == none
-- native93-0226: mul64
#guard mul64 (9223372036854775806) (-9223372036854775808) == none
-- native93-0227: mul64
#guard mul64 (9223372036854775806) (-9223372036854775807) == none
-- native93-0228: mul64
#guard mul64 (9223372036854775806) (-2) == none
-- native93-0229: mul64
#guard mul64 (9223372036854775806) (-1) == some (-9223372036854775806)
-- native93-0230: mul64
#guard mul64 (9223372036854775806) (0) == some (0)
-- native93-0231: mul64
#guard mul64 (9223372036854775806) (1) == some (9223372036854775806)
-- native93-0232: mul64
#guard mul64 (9223372036854775806) (2) == none
-- native93-0233: mul64
#guard mul64 (9223372036854775806) (9223372036854775806) == none
-- native93-0234: mul64
#guard mul64 (9223372036854775806) (9223372036854775807) == none
-- native93-0235: mul64
#guard mul64 (9223372036854775807) (-9223372036854775808) == none
-- native93-0236: mul64
#guard mul64 (9223372036854775807) (-9223372036854775807) == none
-- native93-0237: mul64
#guard mul64 (9223372036854775807) (-2) == none
-- native93-0238: mul64
#guard mul64 (9223372036854775807) (-1) == some (-9223372036854775807)
-- native93-0239: mul64
#guard mul64 (9223372036854775807) (0) == some (0)
-- native93-0240: mul64
#guard mul64 (9223372036854775807) (1) == some (9223372036854775807)
-- native93-0241: mul64
#guard mul64 (9223372036854775807) (2) == none
-- native93-0242: mul64
#guard mul64 (9223372036854775807) (9223372036854775806) == none
-- native93-0243: mul64
#guard mul64 (9223372036854775807) (9223372036854775807) == none
-- native93-0244: mh64
#guard mhRaw (-9223372036854775808,-9223372036854775808) (-9223372036854775808,-9223372036854775808) (-9223372036854775808,-9223372036854775808) == .accept
-- native93-0245: mh64
#guard mhRaw (-9223372036854775808,-9223372036854775808) (-9223372036854775808,9223372036854775807) (-9223372036854775808,9223372036854775807) == .overflow
-- native93-0246: mh64
#guard mhRaw (-9223372036854775808,-9223372036854775808) (-5,-4) (-5,-4) == .accept
-- native93-0247: mh64
#guard mhRaw (-9223372036854775808,-9223372036854775808) (-2,-2) (-2,-2) == .accept
-- native93-0248: mh64
#guard mhRaw (-9223372036854775808,-9223372036854775808) (-2,1) (-2,1) == .accept
-- native93-0249: mh64
#guard mhRaw (-9223372036854775808,-9223372036854775808) (0,0) (0,0) == .accept
-- native93-0250: mh64
#guard mhRaw (-9223372036854775808,-9223372036854775808) (1,3) (1,3) == .accept
-- native93-0251: mh64
#guard mhRaw (-9223372036854775808,-9223372036854775808) (9223372036854775807,9223372036854775807) (9223372036854775807,9223372036854775807) == .accept
-- native93-0252: mh64
#guard mhRaw (-9223372036854775808,-9223372036854775808) (2,1) (2,1) == .invalidInterval
-- native93-0253: mh64
#guard mhRaw (-9223372036854775808,9223372036854775807) (-9223372036854775808,-9223372036854775808) (-5,-4) == .ambiguous
-- native93-0254: mh64
#guard mhRaw (-9223372036854775808,9223372036854775807) (-9223372036854775808,9223372036854775807) (-2,-2) == .overflow
-- native93-0255: mh64
#guard mhRaw (-9223372036854775808,9223372036854775807) (-5,-4) (-2,1) == .ambiguous
-- native93-0256: mh64
#guard mhRaw (-9223372036854775808,9223372036854775807) (-2,-2) (0,0) == .ambiguous
-- native93-0257: mh64
#guard mhRaw (-9223372036854775808,9223372036854775807) (-2,1) (1,3) == .ambiguous
-- native93-0258: mh64
#guard mhRaw (-9223372036854775808,9223372036854775807) (0,0) (9223372036854775807,9223372036854775807) == .ambiguous
-- native93-0259: mh64
#guard mhRaw (-9223372036854775808,9223372036854775807) (1,3) (2,1) == .invalidInterval
-- native93-0260: mh64
#guard mhRaw (-9223372036854775808,9223372036854775807) (9223372036854775807,9223372036854775807) (-9223372036854775808,-9223372036854775808) == .overflow
-- native93-0261: mh64
#guard mhRaw (-9223372036854775808,9223372036854775807) (2,1) (-9223372036854775808,9223372036854775807) == .invalidInterval
-- native93-0262: mh64
#guard mhRaw (-5,-4) (-9223372036854775808,-9223372036854775808) (-2,1) == .overflow
-- native93-0263: mh64
#guard mhRaw (-5,-4) (-9223372036854775808,9223372036854775807) (0,0) == .ambiguous
-- native93-0264: mh64
#guard mhRaw (-5,-4) (-5,-4) (1,3) == .ambiguous
-- native93-0265: mh64
#guard mhRaw (-5,-4) (-2,-2) (9223372036854775807,9223372036854775807) == .overflow
-- native93-0266: mh64
#guard mhRaw (-5,-4) (-2,1) (2,1) == .invalidInterval
-- native93-0267: mh64
#guard mhRaw (-5,-4) (0,0) (-9223372036854775808,-9223372036854775808) == .overflow
-- native93-0268: mh64
#guard mhRaw (-5,-4) (1,3) (-9223372036854775808,9223372036854775807) == .overflow
-- native93-0269: mh64
#guard mhRaw (-5,-4) (9223372036854775807,9223372036854775807) (-5,-4) == .overflow
-- native93-0270: mh64
#guard mhRaw (-5,-4) (2,1) (-2,-2) == .invalidInterval
-- native93-0271: mh64
#guard mhRaw (-2,-2) (-9223372036854775808,-9223372036854775808) (1,3) == .overflow
-- native93-0272: mh64
#guard mhRaw (-2,-2) (-9223372036854775808,9223372036854775807) (9223372036854775807,9223372036854775807) == .overflow
-- native93-0273: mh64
#guard mhRaw (-2,-2) (-5,-4) (2,1) == .invalidInterval
-- native93-0274: mh64
#guard mhRaw (-2,-2) (-2,-2) (-9223372036854775808,-9223372036854775808) == .accept
-- native93-0275: mh64
#guard mhRaw (-2,-2) (-2,1) (-9223372036854775808,9223372036854775807) == .overflow
-- native93-0276: mh64
#guard mhRaw (-2,-2) (0,0) (-5,-4) == .accept
-- native93-0277: mh64
#guard mhRaw (-2,-2) (1,3) (-2,-2) == .accept
-- native93-0278: mh64
#guard mhRaw (-2,-2) (9223372036854775807,9223372036854775807) (-2,1) == .overflow
-- native93-0279: mh64
#guard mhRaw (-2,-2) (2,1) (0,0) == .invalidInterval
-- native93-0280: mh64
#guard mhRaw (-2,1) (-9223372036854775808,-9223372036854775808) (2,1) == .invalidInterval
-- native93-0281: mh64
#guard mhRaw (-2,1) (-9223372036854775808,9223372036854775807) (-9223372036854775808,-9223372036854775808) == .overflow
-- native93-0282: mh64
#guard mhRaw (-2,1) (-5,-4) (-9223372036854775808,9223372036854775807) == .overflow
-- native93-0283: mh64
#guard mhRaw (-2,1) (-2,-2) (-5,-4) == .ambiguous
-- native93-0284: mh64
#guard mhRaw (-2,1) (-2,1) (-2,-2) == .ambiguous
-- native93-0285: mh64
#guard mhRaw (-2,1) (0,0) (-2,1) == .ambiguous
-- native93-0286: mh64
#guard mhRaw (-2,1) (1,3) (0,0) == .ambiguous
-- native93-0287: mh64
#guard mhRaw (-2,1) (9223372036854775807,9223372036854775807) (1,3) == .ambiguous
-- native93-0288: mh64
#guard mhRaw (-2,1) (2,1) (9223372036854775807,9223372036854775807) == .invalidInterval
-- native93-0289: mh64
#guard mhRaw (0,0) (-9223372036854775808,-9223372036854775808) (-9223372036854775808,9223372036854775807) == .overflow
-- native93-0290: mh64
#guard mhRaw (0,0) (-9223372036854775808,9223372036854775807) (-5,-4) == .overflow
-- native93-0291: mh64
#guard mhRaw (0,0) (-5,-4) (-2,-2) == .reject
-- native93-0292: mh64
#guard mhRaw (0,0) (-2,-2) (-2,1) == .ambiguous
-- native93-0293: mh64
#guard mhRaw (0,0) (-2,1) (0,0) == .ambiguous
-- native93-0294: mh64
#guard mhRaw (0,0) (0,0) (1,3) == .reject
-- native93-0295: mh64
#guard mhRaw (0,0) (1,3) (9223372036854775807,9223372036854775807) == .reject
-- native93-0296: mh64
#guard mhRaw (0,0) (9223372036854775807,9223372036854775807) (2,1) == .invalidInterval
-- native93-0297: mh64
#guard mhRaw (0,0) (2,1) (-9223372036854775808,-9223372036854775808) == .invalidInterval
-- native93-0298: mh64
#guard mhRaw (1,3) (-9223372036854775808,-9223372036854775808) (-2,-2) == .reject
-- native93-0299: mh64
#guard mhRaw (1,3) (-9223372036854775808,9223372036854775807) (-2,1) == .overflow
-- native93-0300: mh64
#guard mhRaw (1,3) (-5,-4) (0,0) == .reject
-- native93-0301: mh64
#guard mhRaw (1,3) (-2,-2) (1,3) == .reject
-- native93-0302: mh64
#guard mhRaw (1,3) (-2,1) (9223372036854775807,9223372036854775807) == .overflow
-- native93-0303: mh64
#guard mhRaw (1,3) (0,0) (2,1) == .invalidInterval
-- native93-0304: mh64
#guard mhRaw (1,3) (1,3) (-9223372036854775808,-9223372036854775808) == .overflow
-- native93-0305: mh64
#guard mhRaw (1,3) (9223372036854775807,9223372036854775807) (-9223372036854775808,9223372036854775807) == .overflow
-- native93-0306: mh64
#guard mhRaw (1,3) (2,1) (-5,-4) == .invalidInterval
-- native93-0307: mh64
#guard mhRaw (9223372036854775807,9223372036854775807) (-9223372036854775808,-9223372036854775808) (0,0) == .reject
-- native93-0308: mh64
#guard mhRaw (9223372036854775807,9223372036854775807) (-9223372036854775808,9223372036854775807) (1,3) == .overflow
-- native93-0309: mh64
#guard mhRaw (9223372036854775807,9223372036854775807) (-5,-4) (9223372036854775807,9223372036854775807) == .overflow
-- native93-0310: mh64
#guard mhRaw (9223372036854775807,9223372036854775807) (-2,-2) (2,1) == .invalidInterval
-- native93-0311: mh64
#guard mhRaw (9223372036854775807,9223372036854775807) (-2,1) (-9223372036854775808,-9223372036854775808) == .overflow
-- native93-0312: mh64
#guard mhRaw (9223372036854775807,9223372036854775807) (0,0) (-9223372036854775808,9223372036854775807) == .overflow
-- native93-0313: mh64
#guard mhRaw (9223372036854775807,9223372036854775807) (1,3) (-5,-4) == .reject
-- native93-0314: mh64
#guard mhRaw (9223372036854775807,9223372036854775807) (9223372036854775807,9223372036854775807) (-2,-2) == .overflow
-- native93-0315: mh64
#guard mhRaw (9223372036854775807,9223372036854775807) (2,1) (-2,1) == .invalidInterval
-- native93-0316: mh64
#guard mhRaw (2,1) (-9223372036854775808,-9223372036854775808) (9223372036854775807,9223372036854775807) == .invalidInterval
-- native93-0317: mh64
#guard mhRaw (2,1) (-9223372036854775808,9223372036854775807) (2,1) == .invalidInterval
-- native93-0318: mh64
#guard mhRaw (2,1) (-5,-4) (-9223372036854775808,-9223372036854775808) == .invalidInterval
-- native93-0319: mh64
#guard mhRaw (2,1) (-2,-2) (-9223372036854775808,9223372036854775807) == .invalidInterval
-- native93-0320: mh64
#guard mhRaw (2,1) (-2,1) (-5,-4) == .invalidInterval
-- native93-0321: mh64
#guard mhRaw (2,1) (0,0) (-2,-2) == .invalidInterval
-- native93-0322: mh64
#guard mhRaw (2,1) (1,3) (-2,1) == .invalidInterval
-- native93-0323: mh64
#guard mhRaw (2,1) (9223372036854775807,9223372036854775807) (0,0) == .invalidInterval
-- native93-0324: mh64
#guard mhRaw (2,1) (2,1) (1,3) == .invalidInterval
-- native93-0325: mh64
#guard mhRaw (-3,-3) (0,0) (3,3) == .accept
-- native93-0326: mh64
#guard mhRaw (-2,-2) (0,0) (3,3) == .reject
-- native93-0327: mh64
#guard mhRaw (-4,-2) (0,0) (3,3) == .ambiguous
-- native93-0328: select_rank
#guard selectWord [] 0 == none
-- native93-0329: resample_one
#guard resampleOne [] 0 == .zeroTotal
-- native93-0330: select_rank
#guard selectWord [] 1 == none
-- native93-0331: resample_one
#guard resampleOne [] 1 == .zeroTotal
-- native93-0332: select_rank
#guard selectWord [] 2 == none
-- native93-0333: resample_one
#guard resampleOne [] 2 == .zeroTotal
-- native93-0334: select_rank
#guard selectWord [] 3 == none
-- native93-0335: resample_one
#guard resampleOne [] 3 == .zeroTotal
-- native93-0336: select_rank
#guard selectWord [] 4 == none
-- native93-0337: resample_one
#guard resampleOne [] 4 == .zeroTotal
-- native93-0338: select_rank
#guard selectWord [] 5 == none
-- native93-0339: resample_one
#guard resampleOne [] 5 == .zeroTotal
-- native93-0340: select_rank
#guard selectWord [] 18446744073709551613 == none
-- native93-0341: resample_one
#guard resampleOne [] 18446744073709551613 == .zeroTotal
-- native93-0342: select_rank
#guard selectWord [] 18446744073709551614 == none
-- native93-0343: resample_one
#guard resampleOne [] 18446744073709551614 == .zeroTotal
-- native93-0344: select_rank
#guard selectWord [] 18446744073709551615 == none
-- native93-0345: resample_one
#guard resampleOne [] 18446744073709551615 == .zeroTotal
-- native93-0346: select_rank
#guard selectWord [0] 0 == none
-- native93-0347: resample_one
#guard resampleOne [0] 0 == .zeroTotal
-- native93-0348: select_rank
#guard selectWord [0] 1 == none
-- native93-0349: resample_one
#guard resampleOne [0] 1 == .zeroTotal
-- native93-0350: select_rank
#guard selectWord [0] 2 == none
-- native93-0351: resample_one
#guard resampleOne [0] 2 == .zeroTotal
-- native93-0352: select_rank
#guard selectWord [0] 3 == none
-- native93-0353: resample_one
#guard resampleOne [0] 3 == .zeroTotal
-- native93-0354: select_rank
#guard selectWord [0] 4 == none
-- native93-0355: resample_one
#guard resampleOne [0] 4 == .zeroTotal
-- native93-0356: select_rank
#guard selectWord [0] 5 == none
-- native93-0357: resample_one
#guard resampleOne [0] 5 == .zeroTotal
-- native93-0358: select_rank
#guard selectWord [0] 18446744073709551613 == none
-- native93-0359: resample_one
#guard resampleOne [0] 18446744073709551613 == .zeroTotal
-- native93-0360: select_rank
#guard selectWord [0] 18446744073709551614 == none
-- native93-0361: resample_one
#guard resampleOne [0] 18446744073709551614 == .zeroTotal
-- native93-0362: select_rank
#guard selectWord [0] 18446744073709551615 == none
-- native93-0363: resample_one
#guard resampleOne [0] 18446744073709551615 == .zeroTotal
-- native93-0364: select_rank
#guard selectWord [1] 0 == some (0)
-- native93-0365: resample_one
#guard resampleOne [1] 0 == .ancestor 0
-- native93-0366: select_rank
#guard selectWord [1] 1 == none
-- native93-0367: resample_one
#guard resampleOne [1] 1 == .ancestor 0
-- native93-0368: select_rank
#guard selectWord [1] 2 == none
-- native93-0369: resample_one
#guard resampleOne [1] 2 == .ancestor 0
-- native93-0370: select_rank
#guard selectWord [1] 3 == none
-- native93-0371: resample_one
#guard resampleOne [1] 3 == .ancestor 0
-- native93-0372: select_rank
#guard selectWord [1] 4 == none
-- native93-0373: resample_one
#guard resampleOne [1] 4 == .ancestor 0
-- native93-0374: select_rank
#guard selectWord [1] 5 == none
-- native93-0375: resample_one
#guard resampleOne [1] 5 == .ancestor 0
-- native93-0376: select_rank
#guard selectWord [1] 18446744073709551613 == none
-- native93-0377: resample_one
#guard resampleOne [1] 18446744073709551613 == .ancestor 0
-- native93-0378: select_rank
#guard selectWord [1] 18446744073709551614 == none
-- native93-0379: resample_one
#guard resampleOne [1] 18446744073709551614 == .ancestor 0
-- native93-0380: select_rank
#guard selectWord [1] 18446744073709551615 == none
-- native93-0381: resample_one
#guard resampleOne [1] 18446744073709551615 == .ancestor 0
-- native93-0382: select_rank
#guard selectWord [0, 2, 0, 3] 0 == some (1)
-- native93-0383: resample_one
#guard resampleOne [0, 2, 0, 3] 0 == .ancestor 1
-- native93-0384: select_rank
#guard selectWord [0, 2, 0, 3] 1 == some (1)
-- native93-0385: resample_one
#guard resampleOne [0, 2, 0, 3] 1 == .ancestor 1
-- native93-0386: select_rank
#guard selectWord [0, 2, 0, 3] 2 == some (3)
-- native93-0387: resample_one
#guard resampleOne [0, 2, 0, 3] 2 == .ancestor 3
-- native93-0388: select_rank
#guard selectWord [0, 2, 0, 3] 3 == some (3)
-- native93-0389: resample_one
#guard resampleOne [0, 2, 0, 3] 3 == .ancestor 3
-- native93-0390: select_rank
#guard selectWord [0, 2, 0, 3] 4 == some (3)
-- native93-0391: resample_one
#guard resampleOne [0, 2, 0, 3] 4 == .ancestor 3
-- native93-0392: select_rank
#guard selectWord [0, 2, 0, 3] 5 == none
-- native93-0393: resample_one
#guard resampleOne [0, 2, 0, 3] 5 == .ancestor 1
-- native93-0394: select_rank
#guard selectWord [0, 2, 0, 3] 18446744073709551613 == none
-- native93-0395: resample_one
#guard resampleOne [0, 2, 0, 3] 18446744073709551613 == .ancestor 3
-- native93-0396: select_rank
#guard selectWord [0, 2, 0, 3] 18446744073709551614 == none
-- native93-0397: resample_one
#guard resampleOne [0, 2, 0, 3] 18446744073709551614 == .ancestor 3
-- native93-0398: select_rank
#guard selectWord [0, 2, 0, 3] 18446744073709551615 == none
-- native93-0399: resample_one
#guard resampleOne [0, 2, 0, 3] 18446744073709551615 == .retry
-- native93-0400: select_rank
#guard selectWord [2, 1, 0] 0 == some (0)
-- native93-0401: resample_one
#guard resampleOne [2, 1, 0] 0 == .ancestor 0
-- native93-0402: select_rank
#guard selectWord [2, 1, 0] 1 == some (0)
-- native93-0403: resample_one
#guard resampleOne [2, 1, 0] 1 == .ancestor 0
-- native93-0404: select_rank
#guard selectWord [2, 1, 0] 2 == some (1)
-- native93-0405: resample_one
#guard resampleOne [2, 1, 0] 2 == .ancestor 1
-- native93-0406: select_rank
#guard selectWord [2, 1, 0] 3 == none
-- native93-0407: resample_one
#guard resampleOne [2, 1, 0] 3 == .ancestor 0
-- native93-0408: select_rank
#guard selectWord [2, 1, 0] 4 == none
-- native93-0409: resample_one
#guard resampleOne [2, 1, 0] 4 == .ancestor 0
-- native93-0410: select_rank
#guard selectWord [2, 1, 0] 5 == none
-- native93-0411: resample_one
#guard resampleOne [2, 1, 0] 5 == .ancestor 1
-- native93-0412: select_rank
#guard selectWord [2, 1, 0] 18446744073709551613 == none
-- native93-0413: resample_one
#guard resampleOne [2, 1, 0] 18446744073709551613 == .ancestor 0
-- native93-0414: select_rank
#guard selectWord [2, 1, 0] 18446744073709551614 == none
-- native93-0415: resample_one
#guard resampleOne [2, 1, 0] 18446744073709551614 == .ancestor 1
-- native93-0416: select_rank
#guard selectWord [2, 1, 0] 18446744073709551615 == none
-- native93-0417: resample_one
#guard resampleOne [2, 1, 0] 18446744073709551615 == .retry
-- native93-0418: select_rank
#guard selectWord [18446744073709551615, 1] 0 == some (0)
-- native93-0419: resample_one
#guard resampleOne [18446744073709551615, 1] 0 == .ancestor 0
-- native93-0420: select_rank
#guard selectWord [18446744073709551615, 1] 1 == some (0)
-- native93-0421: resample_one
#guard resampleOne [18446744073709551615, 1] 1 == .ancestor 0
-- native93-0422: select_rank
#guard selectWord [18446744073709551615, 1] 2 == some (0)
-- native93-0423: resample_one
#guard resampleOne [18446744073709551615, 1] 2 == .ancestor 0
-- native93-0424: select_rank
#guard selectWord [18446744073709551615, 1] 3 == some (0)
-- native93-0425: resample_one
#guard resampleOne [18446744073709551615, 1] 3 == .ancestor 0
-- native93-0426: select_rank
#guard selectWord [18446744073709551615, 1] 4 == some (0)
-- native93-0427: resample_one
#guard resampleOne [18446744073709551615, 1] 4 == .ancestor 0
-- native93-0428: select_rank
#guard selectWord [18446744073709551615, 1] 5 == some (0)
-- native93-0429: resample_one
#guard resampleOne [18446744073709551615, 1] 5 == .ancestor 0
-- native93-0430: select_rank
#guard selectWord [18446744073709551615, 1] 18446744073709551613 == some (0)
-- native93-0431: resample_one
#guard resampleOne [18446744073709551615, 1] 18446744073709551613 == .ancestor 0
-- native93-0432: select_rank
#guard selectWord [18446744073709551615, 1] 18446744073709551614 == some (0)
-- native93-0433: resample_one
#guard resampleOne [18446744073709551615, 1] 18446744073709551614 == .ancestor 0
-- native93-0434: select_rank
#guard selectWord [18446744073709551615, 1] 18446744073709551615 == some (1)
-- native93-0435: resample_one
#guard resampleOne [18446744073709551615, 1] 18446744073709551615 == .ancestor 1
-- native93-0436: select_rank
#guard selectWord [18446744073709551615, 2] 0 == some (0)
-- native93-0437: resample_one
#guard resampleOne [18446744073709551615, 2] 0 == .weightOverflow
-- native93-0438: select_rank
#guard selectWord [18446744073709551615, 2] 1 == some (0)
-- native93-0439: resample_one
#guard resampleOne [18446744073709551615, 2] 1 == .weightOverflow
-- native93-0440: select_rank
#guard selectWord [18446744073709551615, 2] 2 == some (0)
-- native93-0441: resample_one
#guard resampleOne [18446744073709551615, 2] 2 == .weightOverflow
-- native93-0442: select_rank
#guard selectWord [18446744073709551615, 2] 3 == some (0)
-- native93-0443: resample_one
#guard resampleOne [18446744073709551615, 2] 3 == .weightOverflow
-- native93-0444: select_rank
#guard selectWord [18446744073709551615, 2] 4 == some (0)
-- native93-0445: resample_one
#guard resampleOne [18446744073709551615, 2] 4 == .weightOverflow
-- native93-0446: select_rank
#guard selectWord [18446744073709551615, 2] 5 == some (0)
-- native93-0447: resample_one
#guard resampleOne [18446744073709551615, 2] 5 == .weightOverflow
-- native93-0448: select_rank
#guard selectWord [18446744073709551615, 2] 18446744073709551613 == some (0)
-- native93-0449: resample_one
#guard resampleOne [18446744073709551615, 2] 18446744073709551613 == .weightOverflow
-- native93-0450: select_rank
#guard selectWord [18446744073709551615, 2] 18446744073709551614 == some (0)
-- native93-0451: resample_one
#guard resampleOne [18446744073709551615, 2] 18446744073709551614 == .weightOverflow
-- native93-0452: select_rank
#guard selectWord [18446744073709551615, 2] 18446744073709551615 == some (1)
-- native93-0453: resample_one
#guard resampleOne [18446744073709551615, 2] 18446744073709551615 == .weightOverflow
-- native93-0454: select_rank
#guard selectWord [0, 18446744073709551615, 18446744073709551615] 0 == some (1)
-- native93-0455: resample_one
#guard resampleOne [0, 18446744073709551615, 18446744073709551615] 0 == .weightOverflow
-- native93-0456: select_rank
#guard selectWord [0, 18446744073709551615, 18446744073709551615] 1 == some (1)
-- native93-0457: resample_one
#guard resampleOne [0, 18446744073709551615, 18446744073709551615] 1 == .weightOverflow
-- native93-0458: select_rank
#guard selectWord [0, 18446744073709551615, 18446744073709551615] 2 == some (1)
-- native93-0459: resample_one
#guard resampleOne [0, 18446744073709551615, 18446744073709551615] 2 == .weightOverflow
-- native93-0460: select_rank
#guard selectWord [0, 18446744073709551615, 18446744073709551615] 3 == some (1)
-- native93-0461: resample_one
#guard resampleOne [0, 18446744073709551615, 18446744073709551615] 3 == .weightOverflow
-- native93-0462: select_rank
#guard selectWord [0, 18446744073709551615, 18446744073709551615] 4 == some (1)
-- native93-0463: resample_one
#guard resampleOne [0, 18446744073709551615, 18446744073709551615] 4 == .weightOverflow
-- native93-0464: select_rank
#guard selectWord [0, 18446744073709551615, 18446744073709551615] 5 == some (1)
-- native93-0465: resample_one
#guard resampleOne [0, 18446744073709551615, 18446744073709551615] 5 == .weightOverflow
-- native93-0466: select_rank
#guard selectWord [0, 18446744073709551615, 18446744073709551615] 18446744073709551613 == some (1)
-- native93-0467: resample_one
#guard resampleOne [0, 18446744073709551615, 18446744073709551615] 18446744073709551613 == .weightOverflow
-- native93-0468: select_rank
#guard selectWord [0, 18446744073709551615, 18446744073709551615] 18446744073709551614 == some (1)
-- native93-0469: resample_one
#guard resampleOne [0, 18446744073709551615, 18446744073709551615] 18446744073709551614 == .weightOverflow
-- native93-0470: select_rank
#guard selectWord [0, 18446744073709551615, 18446744073709551615] 18446744073709551615 == some (2)
-- native93-0471: resample_one
#guard resampleOne [0, 18446744073709551615, 18446744073709551615] 18446744073709551615 == .weightOverflow
-- native93-0472: select_rank
#guard selectWord [0, 0] 0 == none
-- native93-0473: resample_one
#guard resampleOne [0, 0] 0 == .zeroTotal
-- native93-0474: select_rank
#guard selectWord [0, 0] 1 == none
-- native93-0475: resample_one
#guard resampleOne [0, 0] 1 == .zeroTotal
-- native93-0476: select_rank
#guard selectWord [0, 0] 2 == none
-- native93-0477: resample_one
#guard resampleOne [0, 0] 2 == .zeroTotal
-- native93-0478: select_rank
#guard selectWord [0, 0] 3 == none
-- native93-0479: resample_one
#guard resampleOne [0, 0] 3 == .zeroTotal
-- native93-0480: select_rank
#guard selectWord [0, 0] 4 == none
-- native93-0481: resample_one
#guard resampleOne [0, 0] 4 == .zeroTotal
-- native93-0482: select_rank
#guard selectWord [0, 0] 5 == none
-- native93-0483: resample_one
#guard resampleOne [0, 0] 5 == .zeroTotal
-- native93-0484: select_rank
#guard selectWord [0, 0] 18446744073709551613 == none
-- native93-0485: resample_one
#guard resampleOne [0, 0] 18446744073709551613 == .zeroTotal
-- native93-0486: select_rank
#guard selectWord [0, 0] 18446744073709551614 == none
-- native93-0487: resample_one
#guard resampleOne [0, 0] 18446744073709551614 == .zeroTotal
-- native93-0488: select_rank
#guard selectWord [0, 0] 18446744073709551615 == none
-- native93-0489: resample_one
#guard resampleOne [0, 0] 18446744073709551615 == .zeroTotal
-- native93-0490: bounded_rank
#guard rankWord 0 0 == .invalidBound
-- native93-0491: bounded_rank
#guard rankWord 0 1 == .invalidBound
-- native93-0492: bounded_rank
#guard rankWord 0 2 == .invalidBound
-- native93-0493: bounded_rank
#guard rankWord 0 18446744073709551614 == .invalidBound
-- native93-0494: bounded_rank
#guard rankWord 0 18446744073709551615 == .invalidBound
-- native93-0495: bounded_rank
#guard rankWord 1 0 == .rank 0
-- native93-0496: bounded_rank
#guard rankWord 1 1 == .rank 0
-- native93-0497: bounded_rank
#guard rankWord 1 2 == .rank 0
-- native93-0498: bounded_rank
#guard rankWord 1 18446744073709551614 == .rank 0
-- native93-0499: bounded_rank
#guard rankWord 1 18446744073709551615 == .rank 0
-- native93-0500: bounded_rank
#guard rankWord 2 0 == .rank 0
-- native93-0501: bounded_rank
#guard rankWord 2 1 == .rank 1
-- native93-0502: bounded_rank
#guard rankWord 2 2 == .rank 0
-- native93-0503: bounded_rank
#guard rankWord 2 18446744073709551614 == .rank 0
-- native93-0504: bounded_rank
#guard rankWord 2 18446744073709551615 == .rank 1
-- native93-0505: bounded_rank
#guard rankWord 3 0 == .rank 0
-- native93-0506: bounded_rank
#guard rankWord 3 1 == .rank 1
-- native93-0507: bounded_rank
#guard rankWord 3 2 == .rank 2
-- native93-0508: bounded_rank
#guard rankWord 3 18446744073709551614 == .rank 2
-- native93-0509: bounded_rank
#guard rankWord 3 18446744073709551615 == .retry
-- native93-0510: bounded_rank
#guard rankWord 5 0 == .rank 0
-- native93-0511: bounded_rank
#guard rankWord 5 1 == .rank 1
-- native93-0512: bounded_rank
#guard rankWord 5 2 == .rank 2
-- native93-0513: bounded_rank
#guard rankWord 5 18446744073709551614 == .rank 4
-- native93-0514: bounded_rank
#guard rankWord 5 18446744073709551615 == .retry
-- native93-0515: bounded_rank
#guard rankWord 7 0 == .rank 0
-- native93-0516: bounded_rank
#guard rankWord 7 1 == .rank 1
-- native93-0517: bounded_rank
#guard rankWord 7 2 == .rank 2
-- native93-0518: bounded_rank
#guard rankWord 7 18446744073709551613 == .rank 6
-- native93-0519: bounded_rank
#guard rankWord 7 18446744073709551614 == .retry
-- native93-0520: bounded_rank
#guard rankWord 7 18446744073709551615 == .retry
-- native93-0521: bounded_rank
#guard rankWord 4294967296 0 == .rank 0
-- native93-0522: bounded_rank
#guard rankWord 4294967296 1 == .rank 1
-- native93-0523: bounded_rank
#guard rankWord 4294967296 2 == .rank 2
-- native93-0524: bounded_rank
#guard rankWord 4294967296 18446744073709551614 == .rank 4294967294
-- native93-0525: bounded_rank
#guard rankWord 4294967296 18446744073709551615 == .rank 4294967295
-- native93-0526: bounded_rank
#guard rankWord 9223372036854775809 0 == .rank 0
-- native93-0527: bounded_rank
#guard rankWord 9223372036854775809 1 == .rank 1
-- native93-0528: bounded_rank
#guard rankWord 9223372036854775809 2 == .rank 2
-- native93-0529: bounded_rank
#guard rankWord 9223372036854775809 9223372036854775808 == .rank 9223372036854775808
-- native93-0530: bounded_rank
#guard rankWord 9223372036854775809 9223372036854775809 == .retry
-- native93-0531: bounded_rank
#guard rankWord 9223372036854775809 18446744073709551614 == .retry
-- native93-0532: bounded_rank
#guard rankWord 9223372036854775809 18446744073709551615 == .retry
-- native93-0533: bounded_rank
#guard rankWord 18446744073709551615 0 == .rank 0
-- native93-0534: bounded_rank
#guard rankWord 18446744073709551615 1 == .rank 1
-- native93-0535: bounded_rank
#guard rankWord 18446744073709551615 2 == .rank 2
-- native93-0536: bounded_rank
#guard rankWord 18446744073709551615 18446744073709551614 == .rank 18446744073709551614
-- native93-0537: bounded_rank
#guard rankWord 18446744073709551615 18446744073709551615 == .retry
-- native93-0538: bounded_rank
#guard rankWord 18446744073709551616 0 == .rank 0
-- native93-0539: bounded_rank
#guard rankWord 18446744073709551616 1 == .rank 1
-- native93-0540: bounded_rank
#guard rankWord 18446744073709551616 2 == .rank 2
-- native93-0541: bounded_rank
#guard rankWord 18446744073709551616 18446744073709551614 == .rank 18446744073709551614
-- native93-0542: bounded_rank
#guard rankWord 18446744073709551616 18446744073709551615 == .rank 18446744073709551615
-- native93-0543: bounded_rank
#guard rankWord 18446744073709551617 0 == .invalidBound
-- native93-0544: bounded_rank
#guard rankWord 18446744073709551617 1 == .invalidBound
-- native93-0545: bounded_rank
#guard rankWord 18446744073709551617 2 == .invalidBound
-- native93-0546: bounded_rank
#guard rankWord 18446744073709551617 18446744073709551614 == .invalidBound
-- native93-0547: bounded_rank
#guard rankWord 18446744073709551617 18446744073709551615 == .invalidBound
-- native93-0548: bounded_rank
#guard rankWord 340282366920938463463374607431768211455 0 == .invalidBound
-- native93-0549: bounded_rank
#guard rankWord 340282366920938463463374607431768211455 1 == .invalidBound
-- native93-0550: bounded_rank
#guard rankWord 340282366920938463463374607431768211455 2 == .invalidBound
-- native93-0551: bounded_rank
#guard rankWord 340282366920938463463374607431768211455 18446744073709551614 == .invalidBound
-- native93-0552: bounded_rank
#guard rankWord 340282366920938463463374607431768211455 18446744073709551615 == .invalidBound
-- native93-0553: pack_pair
#guard packPair 0 0 0 == none
-- native93-0554: pack_pair
#guard packPair 1 0 0 == some (0)
-- native93-0555: pack_pair
#guard packPair 1 18446744073709551615 0 == some (18446744073709551615)
-- native93-0556: pack_pair
#guard packPair 1 1 1 == none
-- native93-0557: pack_pair
#guard packPair 2 9223372036854775807 1 == some (18446744073709551615)
-- native93-0558: pack_pair
#guard packPair 2 9223372036854775808 0 == none
-- native93-0559: pack_pair
#guard packPair 3 6148914691236517205 0 == some (18446744073709551615)
-- native93-0560: pack_pair
#guard packPair 3 6148914691236517205 1 == none
-- native93-0561: pack_pair
#guard packPair 4294967296 4294967295 4294967295 == some (18446744073709551615)
-- native93-0562: pack_pair
#guard packPair 18446744073709551615 1 0 == some (18446744073709551615)
-- native93-0563: pack_pair
#guard packPair 18446744073709551615 1 1 == none
-- native93-0564: pack_pair
#guard packPair 18446744073709551615 2 0 == none
-- native93-0565: pack_pair
#guard packPair 18446744073709551615 0 18446744073709551615 == none
-- native93-0566: encode_address
#guard encode ⟨0,0,0,0,0⟩ == ⟨0,0,0,0⟩
-- native93-0567: decode_address
#guard decode ⟨0,0,0,0⟩ == ⟨0,0,0,0,0⟩
-- native93-0568: encode_address
#guard encode ⟨18446744073709551615,4294967295,18446744073709551615,4294967295,18446744073709551615⟩ == ⟨18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615⟩
-- native93-0569: decode_address
#guard decode ⟨18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615⟩ == ⟨18446744073709551615,4294967295,18446744073709551615,4294967295,18446744073709551615⟩
-- native93-0570: encode_address
#guard encode ⟨1,2,3,4,5⟩ == ⟨1,8589934596,3,5⟩
-- native93-0571: decode_address
#guard decode ⟨1,8589934596,3,5⟩ == ⟨1,2,3,4,5⟩
-- native93-0572: encode_address
#guard encode ⟨1,2,3,5,5⟩ == ⟨1,8589934597,3,5⟩
-- native93-0573: decode_address
#guard decode ⟨1,8589934597,3,5⟩ == ⟨1,2,3,5,5⟩
-- native93-0574: encode_address
#guard encode ⟨1,3,3,4,5⟩ == ⟨1,12884901892,3,5⟩
-- native93-0575: decode_address
#guard decode ⟨1,12884901892,3,5⟩ == ⟨1,3,3,4,5⟩
-- native93-0576: encode_address
#guard encode ⟨18446744073709551615,0,1,4294967295,0⟩ == ⟨18446744073709551615,4294967295,1,0⟩
-- native93-0577: decode_address
#guard decode ⟨18446744073709551615,4294967295,1,0⟩ == ⟨18446744073709551615,0,1,4294967295,0⟩

end AxiomInfer.NativeReference.Round93

import AxiomInferRound96.WordMir

namespace AxiomInfer.L4Campaign.Round96
open AxiomInfer.NativeReference AxiomInfer.Execution

-- mir96-0001: add64
#guard mirChecked .add (-9223372036854775808) (-9223372036854775808) == none
-- mir96-0002: add64
#guard mirChecked .add (-9223372036854775808) (-9223372036854775807) == none
-- mir96-0003: add64
#guard mirChecked .add (-9223372036854775808) (-2) == none
-- mir96-0004: add64
#guard mirChecked .add (-9223372036854775808) (-1) == none
-- mir96-0005: add64
#guard mirChecked .add (-9223372036854775808) (0) == some (-9223372036854775808)
-- mir96-0006: add64
#guard mirChecked .add (-9223372036854775808) (1) == some (-9223372036854775807)
-- mir96-0007: add64
#guard mirChecked .add (-9223372036854775808) (2) == some (-9223372036854775806)
-- mir96-0008: add64
#guard mirChecked .add (-9223372036854775808) (9223372036854775806) == some (-2)
-- mir96-0009: add64
#guard mirChecked .add (-9223372036854775808) (9223372036854775807) == some (-1)
-- mir96-0010: add64
#guard mirChecked .add (-9223372036854775807) (-9223372036854775808) == none
-- mir96-0011: add64
#guard mirChecked .add (-9223372036854775807) (-9223372036854775807) == none
-- mir96-0012: add64
#guard mirChecked .add (-9223372036854775807) (-2) == none
-- mir96-0013: add64
#guard mirChecked .add (-9223372036854775807) (-1) == some (-9223372036854775808)
-- mir96-0014: add64
#guard mirChecked .add (-9223372036854775807) (0) == some (-9223372036854775807)
-- mir96-0015: add64
#guard mirChecked .add (-9223372036854775807) (1) == some (-9223372036854775806)
-- mir96-0016: add64
#guard mirChecked .add (-9223372036854775807) (2) == some (-9223372036854775805)
-- mir96-0017: add64
#guard mirChecked .add (-9223372036854775807) (9223372036854775806) == some (-1)
-- mir96-0018: add64
#guard mirChecked .add (-9223372036854775807) (9223372036854775807) == some (0)
-- mir96-0019: add64
#guard mirChecked .add (-2) (-9223372036854775808) == none
-- mir96-0020: add64
#guard mirChecked .add (-2) (-9223372036854775807) == none
-- mir96-0021: add64
#guard mirChecked .add (-2) (-2) == some (-4)
-- mir96-0022: add64
#guard mirChecked .add (-2) (-1) == some (-3)
-- mir96-0023: add64
#guard mirChecked .add (-2) (0) == some (-2)
-- mir96-0024: add64
#guard mirChecked .add (-2) (1) == some (-1)
-- mir96-0025: add64
#guard mirChecked .add (-2) (2) == some (0)
-- mir96-0026: add64
#guard mirChecked .add (-2) (9223372036854775806) == some (9223372036854775804)
-- mir96-0027: add64
#guard mirChecked .add (-2) (9223372036854775807) == some (9223372036854775805)
-- mir96-0028: add64
#guard mirChecked .add (-1) (-9223372036854775808) == none
-- mir96-0029: add64
#guard mirChecked .add (-1) (-9223372036854775807) == some (-9223372036854775808)
-- mir96-0030: add64
#guard mirChecked .add (-1) (-2) == some (-3)
-- mir96-0031: add64
#guard mirChecked .add (-1) (-1) == some (-2)
-- mir96-0032: add64
#guard mirChecked .add (-1) (0) == some (-1)
-- mir96-0033: add64
#guard mirChecked .add (-1) (1) == some (0)
-- mir96-0034: add64
#guard mirChecked .add (-1) (2) == some (1)
-- mir96-0035: add64
#guard mirChecked .add (-1) (9223372036854775806) == some (9223372036854775805)
-- mir96-0036: add64
#guard mirChecked .add (-1) (9223372036854775807) == some (9223372036854775806)
-- mir96-0037: add64
#guard mirChecked .add (0) (-9223372036854775808) == some (-9223372036854775808)
-- mir96-0038: add64
#guard mirChecked .add (0) (-9223372036854775807) == some (-9223372036854775807)
-- mir96-0039: add64
#guard mirChecked .add (0) (-2) == some (-2)
-- mir96-0040: add64
#guard mirChecked .add (0) (-1) == some (-1)
-- mir96-0041: add64
#guard mirChecked .add (0) (0) == some (0)
-- mir96-0042: add64
#guard mirChecked .add (0) (1) == some (1)
-- mir96-0043: add64
#guard mirChecked .add (0) (2) == some (2)
-- mir96-0044: add64
#guard mirChecked .add (0) (9223372036854775806) == some (9223372036854775806)
-- mir96-0045: add64
#guard mirChecked .add (0) (9223372036854775807) == some (9223372036854775807)
-- mir96-0046: add64
#guard mirChecked .add (1) (-9223372036854775808) == some (-9223372036854775807)
-- mir96-0047: add64
#guard mirChecked .add (1) (-9223372036854775807) == some (-9223372036854775806)
-- mir96-0048: add64
#guard mirChecked .add (1) (-2) == some (-1)
-- mir96-0049: add64
#guard mirChecked .add (1) (-1) == some (0)
-- mir96-0050: add64
#guard mirChecked .add (1) (0) == some (1)
-- mir96-0051: add64
#guard mirChecked .add (1) (1) == some (2)
-- mir96-0052: add64
#guard mirChecked .add (1) (2) == some (3)
-- mir96-0053: add64
#guard mirChecked .add (1) (9223372036854775806) == some (9223372036854775807)
-- mir96-0054: add64
#guard mirChecked .add (1) (9223372036854775807) == none
-- mir96-0055: add64
#guard mirChecked .add (2) (-9223372036854775808) == some (-9223372036854775806)
-- mir96-0056: add64
#guard mirChecked .add (2) (-9223372036854775807) == some (-9223372036854775805)
-- mir96-0057: add64
#guard mirChecked .add (2) (-2) == some (0)
-- mir96-0058: add64
#guard mirChecked .add (2) (-1) == some (1)
-- mir96-0059: add64
#guard mirChecked .add (2) (0) == some (2)
-- mir96-0060: add64
#guard mirChecked .add (2) (1) == some (3)
-- mir96-0061: add64
#guard mirChecked .add (2) (2) == some (4)
-- mir96-0062: add64
#guard mirChecked .add (2) (9223372036854775806) == none
-- mir96-0063: add64
#guard mirChecked .add (2) (9223372036854775807) == none
-- mir96-0064: add64
#guard mirChecked .add (9223372036854775806) (-9223372036854775808) == some (-2)
-- mir96-0065: add64
#guard mirChecked .add (9223372036854775806) (-9223372036854775807) == some (-1)
-- mir96-0066: add64
#guard mirChecked .add (9223372036854775806) (-2) == some (9223372036854775804)
-- mir96-0067: add64
#guard mirChecked .add (9223372036854775806) (-1) == some (9223372036854775805)
-- mir96-0068: add64
#guard mirChecked .add (9223372036854775806) (0) == some (9223372036854775806)
-- mir96-0069: add64
#guard mirChecked .add (9223372036854775806) (1) == some (9223372036854775807)
-- mir96-0070: add64
#guard mirChecked .add (9223372036854775806) (2) == none
-- mir96-0071: add64
#guard mirChecked .add (9223372036854775806) (9223372036854775806) == none
-- mir96-0072: add64
#guard mirChecked .add (9223372036854775806) (9223372036854775807) == none
-- mir96-0073: add64
#guard mirChecked .add (9223372036854775807) (-9223372036854775808) == some (-1)
-- mir96-0074: add64
#guard mirChecked .add (9223372036854775807) (-9223372036854775807) == some (0)
-- mir96-0075: add64
#guard mirChecked .add (9223372036854775807) (-2) == some (9223372036854775805)
-- mir96-0076: add64
#guard mirChecked .add (9223372036854775807) (-1) == some (9223372036854775806)
-- mir96-0077: add64
#guard mirChecked .add (9223372036854775807) (0) == some (9223372036854775807)
-- mir96-0078: add64
#guard mirChecked .add (9223372036854775807) (1) == none
-- mir96-0079: add64
#guard mirChecked .add (9223372036854775807) (2) == none
-- mir96-0080: add64
#guard mirChecked .add (9223372036854775807) (9223372036854775806) == none
-- mir96-0081: add64
#guard mirChecked .add (9223372036854775807) (9223372036854775807) == none
-- mir96-0082: sub64
#guard mirChecked .sub (-9223372036854775808) (-9223372036854775808) == some (0)
-- mir96-0083: sub64
#guard mirChecked .sub (-9223372036854775808) (-9223372036854775807) == some (-1)
-- mir96-0084: sub64
#guard mirChecked .sub (-9223372036854775808) (-2) == some (-9223372036854775806)
-- mir96-0085: sub64
#guard mirChecked .sub (-9223372036854775808) (-1) == some (-9223372036854775807)
-- mir96-0086: sub64
#guard mirChecked .sub (-9223372036854775808) (0) == some (-9223372036854775808)
-- mir96-0087: sub64
#guard mirChecked .sub (-9223372036854775808) (1) == none
-- mir96-0088: sub64
#guard mirChecked .sub (-9223372036854775808) (2) == none
-- mir96-0089: sub64
#guard mirChecked .sub (-9223372036854775808) (9223372036854775806) == none
-- mir96-0090: sub64
#guard mirChecked .sub (-9223372036854775808) (9223372036854775807) == none
-- mir96-0091: sub64
#guard mirChecked .sub (-9223372036854775807) (-9223372036854775808) == some (1)
-- mir96-0092: sub64
#guard mirChecked .sub (-9223372036854775807) (-9223372036854775807) == some (0)
-- mir96-0093: sub64
#guard mirChecked .sub (-9223372036854775807) (-2) == some (-9223372036854775805)
-- mir96-0094: sub64
#guard mirChecked .sub (-9223372036854775807) (-1) == some (-9223372036854775806)
-- mir96-0095: sub64
#guard mirChecked .sub (-9223372036854775807) (0) == some (-9223372036854775807)
-- mir96-0096: sub64
#guard mirChecked .sub (-9223372036854775807) (1) == some (-9223372036854775808)
-- mir96-0097: sub64
#guard mirChecked .sub (-9223372036854775807) (2) == none
-- mir96-0098: sub64
#guard mirChecked .sub (-9223372036854775807) (9223372036854775806) == none
-- mir96-0099: sub64
#guard mirChecked .sub (-9223372036854775807) (9223372036854775807) == none
-- mir96-0100: sub64
#guard mirChecked .sub (-2) (-9223372036854775808) == some (9223372036854775806)
-- mir96-0101: sub64
#guard mirChecked .sub (-2) (-9223372036854775807) == some (9223372036854775805)
-- mir96-0102: sub64
#guard mirChecked .sub (-2) (-2) == some (0)
-- mir96-0103: sub64
#guard mirChecked .sub (-2) (-1) == some (-1)
-- mir96-0104: sub64
#guard mirChecked .sub (-2) (0) == some (-2)
-- mir96-0105: sub64
#guard mirChecked .sub (-2) (1) == some (-3)
-- mir96-0106: sub64
#guard mirChecked .sub (-2) (2) == some (-4)
-- mir96-0107: sub64
#guard mirChecked .sub (-2) (9223372036854775806) == some (-9223372036854775808)
-- mir96-0108: sub64
#guard mirChecked .sub (-2) (9223372036854775807) == none
-- mir96-0109: sub64
#guard mirChecked .sub (-1) (-9223372036854775808) == some (9223372036854775807)
-- mir96-0110: sub64
#guard mirChecked .sub (-1) (-9223372036854775807) == some (9223372036854775806)
-- mir96-0111: sub64
#guard mirChecked .sub (-1) (-2) == some (1)
-- mir96-0112: sub64
#guard mirChecked .sub (-1) (-1) == some (0)
-- mir96-0113: sub64
#guard mirChecked .sub (-1) (0) == some (-1)
-- mir96-0114: sub64
#guard mirChecked .sub (-1) (1) == some (-2)
-- mir96-0115: sub64
#guard mirChecked .sub (-1) (2) == some (-3)
-- mir96-0116: sub64
#guard mirChecked .sub (-1) (9223372036854775806) == some (-9223372036854775807)
-- mir96-0117: sub64
#guard mirChecked .sub (-1) (9223372036854775807) == some (-9223372036854775808)
-- mir96-0118: sub64
#guard mirChecked .sub (0) (-9223372036854775808) == none
-- mir96-0119: sub64
#guard mirChecked .sub (0) (-9223372036854775807) == some (9223372036854775807)
-- mir96-0120: sub64
#guard mirChecked .sub (0) (-2) == some (2)
-- mir96-0121: sub64
#guard mirChecked .sub (0) (-1) == some (1)
-- mir96-0122: sub64
#guard mirChecked .sub (0) (0) == some (0)
-- mir96-0123: sub64
#guard mirChecked .sub (0) (1) == some (-1)
-- mir96-0124: sub64
#guard mirChecked .sub (0) (2) == some (-2)
-- mir96-0125: sub64
#guard mirChecked .sub (0) (9223372036854775806) == some (-9223372036854775806)
-- mir96-0126: sub64
#guard mirChecked .sub (0) (9223372036854775807) == some (-9223372036854775807)
-- mir96-0127: sub64
#guard mirChecked .sub (1) (-9223372036854775808) == none
-- mir96-0128: sub64
#guard mirChecked .sub (1) (-9223372036854775807) == none
-- mir96-0129: sub64
#guard mirChecked .sub (1) (-2) == some (3)
-- mir96-0130: sub64
#guard mirChecked .sub (1) (-1) == some (2)
-- mir96-0131: sub64
#guard mirChecked .sub (1) (0) == some (1)
-- mir96-0132: sub64
#guard mirChecked .sub (1) (1) == some (0)
-- mir96-0133: sub64
#guard mirChecked .sub (1) (2) == some (-1)
-- mir96-0134: sub64
#guard mirChecked .sub (1) (9223372036854775806) == some (-9223372036854775805)
-- mir96-0135: sub64
#guard mirChecked .sub (1) (9223372036854775807) == some (-9223372036854775806)
-- mir96-0136: sub64
#guard mirChecked .sub (2) (-9223372036854775808) == none
-- mir96-0137: sub64
#guard mirChecked .sub (2) (-9223372036854775807) == none
-- mir96-0138: sub64
#guard mirChecked .sub (2) (-2) == some (4)
-- mir96-0139: sub64
#guard mirChecked .sub (2) (-1) == some (3)
-- mir96-0140: sub64
#guard mirChecked .sub (2) (0) == some (2)
-- mir96-0141: sub64
#guard mirChecked .sub (2) (1) == some (1)
-- mir96-0142: sub64
#guard mirChecked .sub (2) (2) == some (0)
-- mir96-0143: sub64
#guard mirChecked .sub (2) (9223372036854775806) == some (-9223372036854775804)
-- mir96-0144: sub64
#guard mirChecked .sub (2) (9223372036854775807) == some (-9223372036854775805)
-- mir96-0145: sub64
#guard mirChecked .sub (9223372036854775806) (-9223372036854775808) == none
-- mir96-0146: sub64
#guard mirChecked .sub (9223372036854775806) (-9223372036854775807) == none
-- mir96-0147: sub64
#guard mirChecked .sub (9223372036854775806) (-2) == none
-- mir96-0148: sub64
#guard mirChecked .sub (9223372036854775806) (-1) == some (9223372036854775807)
-- mir96-0149: sub64
#guard mirChecked .sub (9223372036854775806) (0) == some (9223372036854775806)
-- mir96-0150: sub64
#guard mirChecked .sub (9223372036854775806) (1) == some (9223372036854775805)
-- mir96-0151: sub64
#guard mirChecked .sub (9223372036854775806) (2) == some (9223372036854775804)
-- mir96-0152: sub64
#guard mirChecked .sub (9223372036854775806) (9223372036854775806) == some (0)
-- mir96-0153: sub64
#guard mirChecked .sub (9223372036854775806) (9223372036854775807) == some (-1)
-- mir96-0154: sub64
#guard mirChecked .sub (9223372036854775807) (-9223372036854775808) == none
-- mir96-0155: sub64
#guard mirChecked .sub (9223372036854775807) (-9223372036854775807) == none
-- mir96-0156: sub64
#guard mirChecked .sub (9223372036854775807) (-2) == none
-- mir96-0157: sub64
#guard mirChecked .sub (9223372036854775807) (-1) == none
-- mir96-0158: sub64
#guard mirChecked .sub (9223372036854775807) (0) == some (9223372036854775807)
-- mir96-0159: sub64
#guard mirChecked .sub (9223372036854775807) (1) == some (9223372036854775806)
-- mir96-0160: sub64
#guard mirChecked .sub (9223372036854775807) (2) == some (9223372036854775805)
-- mir96-0161: sub64
#guard mirChecked .sub (9223372036854775807) (9223372036854775806) == some (1)
-- mir96-0162: sub64
#guard mirChecked .sub (9223372036854775807) (9223372036854775807) == some (0)
-- mir96-0163: mul64
#guard mirChecked .mul (-9223372036854775808) (-9223372036854775808) == none
-- mir96-0164: mul64
#guard mirChecked .mul (-9223372036854775808) (-9223372036854775807) == none
-- mir96-0165: mul64
#guard mirChecked .mul (-9223372036854775808) (-2) == none
-- mir96-0166: mul64
#guard mirChecked .mul (-9223372036854775808) (-1) == none
-- mir96-0167: mul64
#guard mirChecked .mul (-9223372036854775808) (0) == some (0)
-- mir96-0168: mul64
#guard mirChecked .mul (-9223372036854775808) (1) == some (-9223372036854775808)
-- mir96-0169: mul64
#guard mirChecked .mul (-9223372036854775808) (2) == none
-- mir96-0170: mul64
#guard mirChecked .mul (-9223372036854775808) (9223372036854775806) == none
-- mir96-0171: mul64
#guard mirChecked .mul (-9223372036854775808) (9223372036854775807) == none
-- mir96-0172: mul64
#guard mirChecked .mul (-9223372036854775807) (-9223372036854775808) == none
-- mir96-0173: mul64
#guard mirChecked .mul (-9223372036854775807) (-9223372036854775807) == none
-- mir96-0174: mul64
#guard mirChecked .mul (-9223372036854775807) (-2) == none
-- mir96-0175: mul64
#guard mirChecked .mul (-9223372036854775807) (-1) == some (9223372036854775807)
-- mir96-0176: mul64
#guard mirChecked .mul (-9223372036854775807) (0) == some (0)
-- mir96-0177: mul64
#guard mirChecked .mul (-9223372036854775807) (1) == some (-9223372036854775807)
-- mir96-0178: mul64
#guard mirChecked .mul (-9223372036854775807) (2) == none
-- mir96-0179: mul64
#guard mirChecked .mul (-9223372036854775807) (9223372036854775806) == none
-- mir96-0180: mul64
#guard mirChecked .mul (-9223372036854775807) (9223372036854775807) == none
-- mir96-0181: mul64
#guard mirChecked .mul (-2) (-9223372036854775808) == none
-- mir96-0182: mul64
#guard mirChecked .mul (-2) (-9223372036854775807) == none
-- mir96-0183: mul64
#guard mirChecked .mul (-2) (-2) == some (4)
-- mir96-0184: mul64
#guard mirChecked .mul (-2) (-1) == some (2)
-- mir96-0185: mul64
#guard mirChecked .mul (-2) (0) == some (0)
-- mir96-0186: mul64
#guard mirChecked .mul (-2) (1) == some (-2)
-- mir96-0187: mul64
#guard mirChecked .mul (-2) (2) == some (-4)
-- mir96-0188: mul64
#guard mirChecked .mul (-2) (9223372036854775806) == none
-- mir96-0189: mul64
#guard mirChecked .mul (-2) (9223372036854775807) == none
-- mir96-0190: mul64
#guard mirChecked .mul (-1) (-9223372036854775808) == none
-- mir96-0191: mul64
#guard mirChecked .mul (-1) (-9223372036854775807) == some (9223372036854775807)
-- mir96-0192: mul64
#guard mirChecked .mul (-1) (-2) == some (2)
-- mir96-0193: mul64
#guard mirChecked .mul (-1) (-1) == some (1)
-- mir96-0194: mul64
#guard mirChecked .mul (-1) (0) == some (0)
-- mir96-0195: mul64
#guard mirChecked .mul (-1) (1) == some (-1)
-- mir96-0196: mul64
#guard mirChecked .mul (-1) (2) == some (-2)
-- mir96-0197: mul64
#guard mirChecked .mul (-1) (9223372036854775806) == some (-9223372036854775806)
-- mir96-0198: mul64
#guard mirChecked .mul (-1) (9223372036854775807) == some (-9223372036854775807)
-- mir96-0199: mul64
#guard mirChecked .mul (0) (-9223372036854775808) == some (0)
-- mir96-0200: mul64
#guard mirChecked .mul (0) (-9223372036854775807) == some (0)
-- mir96-0201: mul64
#guard mirChecked .mul (0) (-2) == some (0)
-- mir96-0202: mul64
#guard mirChecked .mul (0) (-1) == some (0)
-- mir96-0203: mul64
#guard mirChecked .mul (0) (0) == some (0)
-- mir96-0204: mul64
#guard mirChecked .mul (0) (1) == some (0)
-- mir96-0205: mul64
#guard mirChecked .mul (0) (2) == some (0)
-- mir96-0206: mul64
#guard mirChecked .mul (0) (9223372036854775806) == some (0)
-- mir96-0207: mul64
#guard mirChecked .mul (0) (9223372036854775807) == some (0)
-- mir96-0208: mul64
#guard mirChecked .mul (1) (-9223372036854775808) == some (-9223372036854775808)
-- mir96-0209: mul64
#guard mirChecked .mul (1) (-9223372036854775807) == some (-9223372036854775807)
-- mir96-0210: mul64
#guard mirChecked .mul (1) (-2) == some (-2)
-- mir96-0211: mul64
#guard mirChecked .mul (1) (-1) == some (-1)
-- mir96-0212: mul64
#guard mirChecked .mul (1) (0) == some (0)
-- mir96-0213: mul64
#guard mirChecked .mul (1) (1) == some (1)
-- mir96-0214: mul64
#guard mirChecked .mul (1) (2) == some (2)
-- mir96-0215: mul64
#guard mirChecked .mul (1) (9223372036854775806) == some (9223372036854775806)
-- mir96-0216: mul64
#guard mirChecked .mul (1) (9223372036854775807) == some (9223372036854775807)
-- mir96-0217: mul64
#guard mirChecked .mul (2) (-9223372036854775808) == none
-- mir96-0218: mul64
#guard mirChecked .mul (2) (-9223372036854775807) == none
-- mir96-0219: mul64
#guard mirChecked .mul (2) (-2) == some (-4)
-- mir96-0220: mul64
#guard mirChecked .mul (2) (-1) == some (-2)
-- mir96-0221: mul64
#guard mirChecked .mul (2) (0) == some (0)
-- mir96-0222: mul64
#guard mirChecked .mul (2) (1) == some (2)
-- mir96-0223: mul64
#guard mirChecked .mul (2) (2) == some (4)
-- mir96-0224: mul64
#guard mirChecked .mul (2) (9223372036854775806) == none
-- mir96-0225: mul64
#guard mirChecked .mul (2) (9223372036854775807) == none
-- mir96-0226: mul64
#guard mirChecked .mul (9223372036854775806) (-9223372036854775808) == none
-- mir96-0227: mul64
#guard mirChecked .mul (9223372036854775806) (-9223372036854775807) == none
-- mir96-0228: mul64
#guard mirChecked .mul (9223372036854775806) (-2) == none
-- mir96-0229: mul64
#guard mirChecked .mul (9223372036854775806) (-1) == some (-9223372036854775806)
-- mir96-0230: mul64
#guard mirChecked .mul (9223372036854775806) (0) == some (0)
-- mir96-0231: mul64
#guard mirChecked .mul (9223372036854775806) (1) == some (9223372036854775806)
-- mir96-0232: mul64
#guard mirChecked .mul (9223372036854775806) (2) == none
-- mir96-0233: mul64
#guard mirChecked .mul (9223372036854775806) (9223372036854775806) == none
-- mir96-0234: mul64
#guard mirChecked .mul (9223372036854775806) (9223372036854775807) == none
-- mir96-0235: mul64
#guard mirChecked .mul (9223372036854775807) (-9223372036854775808) == none
-- mir96-0236: mul64
#guard mirChecked .mul (9223372036854775807) (-9223372036854775807) == none
-- mir96-0237: mul64
#guard mirChecked .mul (9223372036854775807) (-2) == none
-- mir96-0238: mul64
#guard mirChecked .mul (9223372036854775807) (-1) == some (-9223372036854775807)
-- mir96-0239: mul64
#guard mirChecked .mul (9223372036854775807) (0) == some (0)
-- mir96-0240: mul64
#guard mirChecked .mul (9223372036854775807) (1) == some (9223372036854775807)
-- mir96-0241: mul64
#guard mirChecked .mul (9223372036854775807) (2) == none
-- mir96-0242: mul64
#guard mirChecked .mul (9223372036854775807) (9223372036854775806) == none
-- mir96-0243: mul64
#guard mirChecked .mul (9223372036854775807) (9223372036854775807) == none
-- mir96-0244: mh64
#guard mirMh (-9223372036854775808,-9223372036854775808) (-9223372036854775808,-9223372036854775808) (-9223372036854775808,-9223372036854775808) == .accept
-- mir96-0245: mh64
#guard mirMh (-9223372036854775808,-9223372036854775808) (-9223372036854775808,9223372036854775807) (-9223372036854775808,9223372036854775807) == .overflow
-- mir96-0246: mh64
#guard mirMh (-9223372036854775808,-9223372036854775808) (-5,-4) (-5,-4) == .accept
-- mir96-0247: mh64
#guard mirMh (-9223372036854775808,-9223372036854775808) (-2,-2) (-2,-2) == .accept
-- mir96-0248: mh64
#guard mirMh (-9223372036854775808,-9223372036854775808) (-2,1) (-2,1) == .accept
-- mir96-0249: mh64
#guard mirMh (-9223372036854775808,-9223372036854775808) (0,0) (0,0) == .accept
-- mir96-0250: mh64
#guard mirMh (-9223372036854775808,-9223372036854775808) (1,3) (1,3) == .accept
-- mir96-0251: mh64
#guard mirMh (-9223372036854775808,-9223372036854775808) (9223372036854775807,9223372036854775807) (9223372036854775807,9223372036854775807) == .accept
-- mir96-0252: mh64
#guard mirMh (-9223372036854775808,-9223372036854775808) (2,1) (2,1) == .invalidInterval
-- mir96-0253: mh64
#guard mirMh (-9223372036854775808,9223372036854775807) (-9223372036854775808,-9223372036854775808) (-5,-4) == .ambiguous
-- mir96-0254: mh64
#guard mirMh (-9223372036854775808,9223372036854775807) (-9223372036854775808,9223372036854775807) (-2,-2) == .overflow
-- mir96-0255: mh64
#guard mirMh (-9223372036854775808,9223372036854775807) (-5,-4) (-2,1) == .ambiguous
-- mir96-0256: mh64
#guard mirMh (-9223372036854775808,9223372036854775807) (-2,-2) (0,0) == .ambiguous
-- mir96-0257: mh64
#guard mirMh (-9223372036854775808,9223372036854775807) (-2,1) (1,3) == .ambiguous
-- mir96-0258: mh64
#guard mirMh (-9223372036854775808,9223372036854775807) (0,0) (9223372036854775807,9223372036854775807) == .ambiguous
-- mir96-0259: mh64
#guard mirMh (-9223372036854775808,9223372036854775807) (1,3) (2,1) == .invalidInterval
-- mir96-0260: mh64
#guard mirMh (-9223372036854775808,9223372036854775807) (9223372036854775807,9223372036854775807) (-9223372036854775808,-9223372036854775808) == .overflow
-- mir96-0261: mh64
#guard mirMh (-9223372036854775808,9223372036854775807) (2,1) (-9223372036854775808,9223372036854775807) == .invalidInterval
-- mir96-0262: mh64
#guard mirMh (-5,-4) (-9223372036854775808,-9223372036854775808) (-2,1) == .overflow
-- mir96-0263: mh64
#guard mirMh (-5,-4) (-9223372036854775808,9223372036854775807) (0,0) == .ambiguous
-- mir96-0264: mh64
#guard mirMh (-5,-4) (-5,-4) (1,3) == .ambiguous
-- mir96-0265: mh64
#guard mirMh (-5,-4) (-2,-2) (9223372036854775807,9223372036854775807) == .overflow
-- mir96-0266: mh64
#guard mirMh (-5,-4) (-2,1) (2,1) == .invalidInterval
-- mir96-0267: mh64
#guard mirMh (-5,-4) (0,0) (-9223372036854775808,-9223372036854775808) == .overflow
-- mir96-0268: mh64
#guard mirMh (-5,-4) (1,3) (-9223372036854775808,9223372036854775807) == .overflow
-- mir96-0269: mh64
#guard mirMh (-5,-4) (9223372036854775807,9223372036854775807) (-5,-4) == .overflow
-- mir96-0270: mh64
#guard mirMh (-5,-4) (2,1) (-2,-2) == .invalidInterval
-- mir96-0271: mh64
#guard mirMh (-2,-2) (-9223372036854775808,-9223372036854775808) (1,3) == .overflow
-- mir96-0272: mh64
#guard mirMh (-2,-2) (-9223372036854775808,9223372036854775807) (9223372036854775807,9223372036854775807) == .overflow
-- mir96-0273: mh64
#guard mirMh (-2,-2) (-5,-4) (2,1) == .invalidInterval
-- mir96-0274: mh64
#guard mirMh (-2,-2) (-2,-2) (-9223372036854775808,-9223372036854775808) == .accept
-- mir96-0275: mh64
#guard mirMh (-2,-2) (-2,1) (-9223372036854775808,9223372036854775807) == .overflow
-- mir96-0276: mh64
#guard mirMh (-2,-2) (0,0) (-5,-4) == .accept
-- mir96-0277: mh64
#guard mirMh (-2,-2) (1,3) (-2,-2) == .accept
-- mir96-0278: mh64
#guard mirMh (-2,-2) (9223372036854775807,9223372036854775807) (-2,1) == .overflow
-- mir96-0279: mh64
#guard mirMh (-2,-2) (2,1) (0,0) == .invalidInterval
-- mir96-0280: mh64
#guard mirMh (-2,1) (-9223372036854775808,-9223372036854775808) (2,1) == .invalidInterval
-- mir96-0281: mh64
#guard mirMh (-2,1) (-9223372036854775808,9223372036854775807) (-9223372036854775808,-9223372036854775808) == .overflow
-- mir96-0282: mh64
#guard mirMh (-2,1) (-5,-4) (-9223372036854775808,9223372036854775807) == .overflow
-- mir96-0283: mh64
#guard mirMh (-2,1) (-2,-2) (-5,-4) == .ambiguous
-- mir96-0284: mh64
#guard mirMh (-2,1) (-2,1) (-2,-2) == .ambiguous
-- mir96-0285: mh64
#guard mirMh (-2,1) (0,0) (-2,1) == .ambiguous
-- mir96-0286: mh64
#guard mirMh (-2,1) (1,3) (0,0) == .ambiguous
-- mir96-0287: mh64
#guard mirMh (-2,1) (9223372036854775807,9223372036854775807) (1,3) == .ambiguous
-- mir96-0288: mh64
#guard mirMh (-2,1) (2,1) (9223372036854775807,9223372036854775807) == .invalidInterval
-- mir96-0289: mh64
#guard mirMh (0,0) (-9223372036854775808,-9223372036854775808) (-9223372036854775808,9223372036854775807) == .overflow
-- mir96-0290: mh64
#guard mirMh (0,0) (-9223372036854775808,9223372036854775807) (-5,-4) == .overflow
-- mir96-0291: mh64
#guard mirMh (0,0) (-5,-4) (-2,-2) == .reject
-- mir96-0292: mh64
#guard mirMh (0,0) (-2,-2) (-2,1) == .ambiguous
-- mir96-0293: mh64
#guard mirMh (0,0) (-2,1) (0,0) == .ambiguous
-- mir96-0294: mh64
#guard mirMh (0,0) (0,0) (1,3) == .reject
-- mir96-0295: mh64
#guard mirMh (0,0) (1,3) (9223372036854775807,9223372036854775807) == .reject
-- mir96-0296: mh64
#guard mirMh (0,0) (9223372036854775807,9223372036854775807) (2,1) == .invalidInterval
-- mir96-0297: mh64
#guard mirMh (0,0) (2,1) (-9223372036854775808,-9223372036854775808) == .invalidInterval
-- mir96-0298: mh64
#guard mirMh (1,3) (-9223372036854775808,-9223372036854775808) (-2,-2) == .reject
-- mir96-0299: mh64
#guard mirMh (1,3) (-9223372036854775808,9223372036854775807) (-2,1) == .overflow
-- mir96-0300: mh64
#guard mirMh (1,3) (-5,-4) (0,0) == .reject
-- mir96-0301: mh64
#guard mirMh (1,3) (-2,-2) (1,3) == .reject
-- mir96-0302: mh64
#guard mirMh (1,3) (-2,1) (9223372036854775807,9223372036854775807) == .overflow
-- mir96-0303: mh64
#guard mirMh (1,3) (0,0) (2,1) == .invalidInterval
-- mir96-0304: mh64
#guard mirMh (1,3) (1,3) (-9223372036854775808,-9223372036854775808) == .overflow
-- mir96-0305: mh64
#guard mirMh (1,3) (9223372036854775807,9223372036854775807) (-9223372036854775808,9223372036854775807) == .overflow
-- mir96-0306: mh64
#guard mirMh (1,3) (2,1) (-5,-4) == .invalidInterval
-- mir96-0307: mh64
#guard mirMh (9223372036854775807,9223372036854775807) (-9223372036854775808,-9223372036854775808) (0,0) == .reject
-- mir96-0308: mh64
#guard mirMh (9223372036854775807,9223372036854775807) (-9223372036854775808,9223372036854775807) (1,3) == .overflow
-- mir96-0309: mh64
#guard mirMh (9223372036854775807,9223372036854775807) (-5,-4) (9223372036854775807,9223372036854775807) == .overflow
-- mir96-0310: mh64
#guard mirMh (9223372036854775807,9223372036854775807) (-2,-2) (2,1) == .invalidInterval
-- mir96-0311: mh64
#guard mirMh (9223372036854775807,9223372036854775807) (-2,1) (-9223372036854775808,-9223372036854775808) == .overflow
-- mir96-0312: mh64
#guard mirMh (9223372036854775807,9223372036854775807) (0,0) (-9223372036854775808,9223372036854775807) == .overflow
-- mir96-0313: mh64
#guard mirMh (9223372036854775807,9223372036854775807) (1,3) (-5,-4) == .reject
-- mir96-0314: mh64
#guard mirMh (9223372036854775807,9223372036854775807) (9223372036854775807,9223372036854775807) (-2,-2) == .overflow
-- mir96-0315: mh64
#guard mirMh (9223372036854775807,9223372036854775807) (2,1) (-2,1) == .invalidInterval
-- mir96-0316: mh64
#guard mirMh (2,1) (-9223372036854775808,-9223372036854775808) (9223372036854775807,9223372036854775807) == .invalidInterval
-- mir96-0317: mh64
#guard mirMh (2,1) (-9223372036854775808,9223372036854775807) (2,1) == .invalidInterval
-- mir96-0318: mh64
#guard mirMh (2,1) (-5,-4) (-9223372036854775808,-9223372036854775808) == .invalidInterval
-- mir96-0319: mh64
#guard mirMh (2,1) (-2,-2) (-9223372036854775808,9223372036854775807) == .invalidInterval
-- mir96-0320: mh64
#guard mirMh (2,1) (-2,1) (-5,-4) == .invalidInterval
-- mir96-0321: mh64
#guard mirMh (2,1) (0,0) (-2,-2) == .invalidInterval
-- mir96-0322: mh64
#guard mirMh (2,1) (1,3) (-2,1) == .invalidInterval
-- mir96-0323: mh64
#guard mirMh (2,1) (9223372036854775807,9223372036854775807) (0,0) == .invalidInterval
-- mir96-0324: mh64
#guard mirMh (2,1) (2,1) (1,3) == .invalidInterval
-- mir96-0325: mh64
#guard mirMh (-3,-3) (0,0) (3,3) == .accept
-- mir96-0326: mh64
#guard mirMh (-2,-2) (0,0) (3,3) == .reject
-- mir96-0327: mh64
#guard mirMh (-4,-2) (0,0) (3,3) == .ambiguous
-- mir96-0328: select_rank
#guard mirScanFrom 0 0 [] == some (none)
-- mir96-0329: resample_one
#guard mirResample [] 0 == some (.zeroTotal)
-- mir96-0330: select_rank
#guard mirScanFrom 0 1 [] == some (none)
-- mir96-0331: resample_one
#guard mirResample [] 1 == some (.zeroTotal)
-- mir96-0332: select_rank
#guard mirScanFrom 0 2 [] == some (none)
-- mir96-0333: resample_one
#guard mirResample [] 2 == some (.zeroTotal)
-- mir96-0334: select_rank
#guard mirScanFrom 0 3 [] == some (none)
-- mir96-0335: resample_one
#guard mirResample [] 3 == some (.zeroTotal)
-- mir96-0336: select_rank
#guard mirScanFrom 0 4 [] == some (none)
-- mir96-0337: resample_one
#guard mirResample [] 4 == some (.zeroTotal)
-- mir96-0338: select_rank
#guard mirScanFrom 0 5 [] == some (none)
-- mir96-0339: resample_one
#guard mirResample [] 5 == some (.zeroTotal)
-- mir96-0340: select_rank
#guard mirScanFrom 0 18446744073709551613 [] == some (none)
-- mir96-0341: resample_one
#guard mirResample [] 18446744073709551613 == some (.zeroTotal)
-- mir96-0342: select_rank
#guard mirScanFrom 0 18446744073709551614 [] == some (none)
-- mir96-0343: resample_one
#guard mirResample [] 18446744073709551614 == some (.zeroTotal)
-- mir96-0344: select_rank
#guard mirScanFrom 0 18446744073709551615 [] == some (none)
-- mir96-0345: resample_one
#guard mirResample [] 18446744073709551615 == some (.zeroTotal)
-- mir96-0346: select_rank
#guard mirScanFrom 0 0 [0] == some (none)
-- mir96-0347: resample_one
#guard mirResample [0] 0 == some (.zeroTotal)
-- mir96-0348: select_rank
#guard mirScanFrom 0 1 [0] == some (none)
-- mir96-0349: resample_one
#guard mirResample [0] 1 == some (.zeroTotal)
-- mir96-0350: select_rank
#guard mirScanFrom 0 2 [0] == some (none)
-- mir96-0351: resample_one
#guard mirResample [0] 2 == some (.zeroTotal)
-- mir96-0352: select_rank
#guard mirScanFrom 0 3 [0] == some (none)
-- mir96-0353: resample_one
#guard mirResample [0] 3 == some (.zeroTotal)
-- mir96-0354: select_rank
#guard mirScanFrom 0 4 [0] == some (none)
-- mir96-0355: resample_one
#guard mirResample [0] 4 == some (.zeroTotal)
-- mir96-0356: select_rank
#guard mirScanFrom 0 5 [0] == some (none)
-- mir96-0357: resample_one
#guard mirResample [0] 5 == some (.zeroTotal)
-- mir96-0358: select_rank
#guard mirScanFrom 0 18446744073709551613 [0] == some (none)
-- mir96-0359: resample_one
#guard mirResample [0] 18446744073709551613 == some (.zeroTotal)
-- mir96-0360: select_rank
#guard mirScanFrom 0 18446744073709551614 [0] == some (none)
-- mir96-0361: resample_one
#guard mirResample [0] 18446744073709551614 == some (.zeroTotal)
-- mir96-0362: select_rank
#guard mirScanFrom 0 18446744073709551615 [0] == some (none)
-- mir96-0363: resample_one
#guard mirResample [0] 18446744073709551615 == some (.zeroTotal)
-- mir96-0364: select_rank
#guard mirScanFrom 0 0 [1] == some (some (0))
-- mir96-0365: resample_one
#guard mirResample [1] 0 == some (.ancestor 0)
-- mir96-0366: select_rank
#guard mirScanFrom 0 1 [1] == some (none)
-- mir96-0367: resample_one
#guard mirResample [1] 1 == some (.ancestor 0)
-- mir96-0368: select_rank
#guard mirScanFrom 0 2 [1] == some (none)
-- mir96-0369: resample_one
#guard mirResample [1] 2 == some (.ancestor 0)
-- mir96-0370: select_rank
#guard mirScanFrom 0 3 [1] == some (none)
-- mir96-0371: resample_one
#guard mirResample [1] 3 == some (.ancestor 0)
-- mir96-0372: select_rank
#guard mirScanFrom 0 4 [1] == some (none)
-- mir96-0373: resample_one
#guard mirResample [1] 4 == some (.ancestor 0)
-- mir96-0374: select_rank
#guard mirScanFrom 0 5 [1] == some (none)
-- mir96-0375: resample_one
#guard mirResample [1] 5 == some (.ancestor 0)
-- mir96-0376: select_rank
#guard mirScanFrom 0 18446744073709551613 [1] == some (none)
-- mir96-0377: resample_one
#guard mirResample [1] 18446744073709551613 == some (.ancestor 0)
-- mir96-0378: select_rank
#guard mirScanFrom 0 18446744073709551614 [1] == some (none)
-- mir96-0379: resample_one
#guard mirResample [1] 18446744073709551614 == some (.ancestor 0)
-- mir96-0380: select_rank
#guard mirScanFrom 0 18446744073709551615 [1] == some (none)
-- mir96-0381: resample_one
#guard mirResample [1] 18446744073709551615 == some (.ancestor 0)
-- mir96-0382: select_rank
#guard mirScanFrom 0 0 [0, 2, 0, 3] == some (some (1))
-- mir96-0383: resample_one
#guard mirResample [0, 2, 0, 3] 0 == some (.ancestor 1)
-- mir96-0384: select_rank
#guard mirScanFrom 0 1 [0, 2, 0, 3] == some (some (1))
-- mir96-0385: resample_one
#guard mirResample [0, 2, 0, 3] 1 == some (.ancestor 1)
-- mir96-0386: select_rank
#guard mirScanFrom 0 2 [0, 2, 0, 3] == some (some (3))
-- mir96-0387: resample_one
#guard mirResample [0, 2, 0, 3] 2 == some (.ancestor 3)
-- mir96-0388: select_rank
#guard mirScanFrom 0 3 [0, 2, 0, 3] == some (some (3))
-- mir96-0389: resample_one
#guard mirResample [0, 2, 0, 3] 3 == some (.ancestor 3)
-- mir96-0390: select_rank
#guard mirScanFrom 0 4 [0, 2, 0, 3] == some (some (3))
-- mir96-0391: resample_one
#guard mirResample [0, 2, 0, 3] 4 == some (.ancestor 3)
-- mir96-0392: select_rank
#guard mirScanFrom 0 5 [0, 2, 0, 3] == some (none)
-- mir96-0393: resample_one
#guard mirResample [0, 2, 0, 3] 5 == some (.ancestor 1)
-- mir96-0394: select_rank
#guard mirScanFrom 0 18446744073709551613 [0, 2, 0, 3] == some (none)
-- mir96-0395: resample_one
#guard mirResample [0, 2, 0, 3] 18446744073709551613 == some (.ancestor 3)
-- mir96-0396: select_rank
#guard mirScanFrom 0 18446744073709551614 [0, 2, 0, 3] == some (none)
-- mir96-0397: resample_one
#guard mirResample [0, 2, 0, 3] 18446744073709551614 == some (.ancestor 3)
-- mir96-0398: select_rank
#guard mirScanFrom 0 18446744073709551615 [0, 2, 0, 3] == some (none)
-- mir96-0399: resample_one
#guard mirResample [0, 2, 0, 3] 18446744073709551615 == some (.retry)
-- mir96-0400: select_rank
#guard mirScanFrom 0 0 [2, 1, 0] == some (some (0))
-- mir96-0401: resample_one
#guard mirResample [2, 1, 0] 0 == some (.ancestor 0)
-- mir96-0402: select_rank
#guard mirScanFrom 0 1 [2, 1, 0] == some (some (0))
-- mir96-0403: resample_one
#guard mirResample [2, 1, 0] 1 == some (.ancestor 0)
-- mir96-0404: select_rank
#guard mirScanFrom 0 2 [2, 1, 0] == some (some (1))
-- mir96-0405: resample_one
#guard mirResample [2, 1, 0] 2 == some (.ancestor 1)
-- mir96-0406: select_rank
#guard mirScanFrom 0 3 [2, 1, 0] == some (none)
-- mir96-0407: resample_one
#guard mirResample [2, 1, 0] 3 == some (.ancestor 0)
-- mir96-0408: select_rank
#guard mirScanFrom 0 4 [2, 1, 0] == some (none)
-- mir96-0409: resample_one
#guard mirResample [2, 1, 0] 4 == some (.ancestor 0)
-- mir96-0410: select_rank
#guard mirScanFrom 0 5 [2, 1, 0] == some (none)
-- mir96-0411: resample_one
#guard mirResample [2, 1, 0] 5 == some (.ancestor 1)
-- mir96-0412: select_rank
#guard mirScanFrom 0 18446744073709551613 [2, 1, 0] == some (none)
-- mir96-0413: resample_one
#guard mirResample [2, 1, 0] 18446744073709551613 == some (.ancestor 0)
-- mir96-0414: select_rank
#guard mirScanFrom 0 18446744073709551614 [2, 1, 0] == some (none)
-- mir96-0415: resample_one
#guard mirResample [2, 1, 0] 18446744073709551614 == some (.ancestor 1)
-- mir96-0416: select_rank
#guard mirScanFrom 0 18446744073709551615 [2, 1, 0] == some (none)
-- mir96-0417: resample_one
#guard mirResample [2, 1, 0] 18446744073709551615 == some (.retry)
-- mir96-0418: select_rank
#guard mirScanFrom 0 0 [18446744073709551615, 1] == some (some (0))
-- mir96-0419: resample_one
#guard mirResample [18446744073709551615, 1] 0 == some (.ancestor 0)
-- mir96-0420: select_rank
#guard mirScanFrom 0 1 [18446744073709551615, 1] == some (some (0))
-- mir96-0421: resample_one
#guard mirResample [18446744073709551615, 1] 1 == some (.ancestor 0)
-- mir96-0422: select_rank
#guard mirScanFrom 0 2 [18446744073709551615, 1] == some (some (0))
-- mir96-0423: resample_one
#guard mirResample [18446744073709551615, 1] 2 == some (.ancestor 0)
-- mir96-0424: select_rank
#guard mirScanFrom 0 3 [18446744073709551615, 1] == some (some (0))
-- mir96-0425: resample_one
#guard mirResample [18446744073709551615, 1] 3 == some (.ancestor 0)
-- mir96-0426: select_rank
#guard mirScanFrom 0 4 [18446744073709551615, 1] == some (some (0))
-- mir96-0427: resample_one
#guard mirResample [18446744073709551615, 1] 4 == some (.ancestor 0)
-- mir96-0428: select_rank
#guard mirScanFrom 0 5 [18446744073709551615, 1] == some (some (0))
-- mir96-0429: resample_one
#guard mirResample [18446744073709551615, 1] 5 == some (.ancestor 0)
-- mir96-0430: select_rank
#guard mirScanFrom 0 18446744073709551613 [18446744073709551615, 1] == some (some (0))
-- mir96-0431: resample_one
#guard mirResample [18446744073709551615, 1] 18446744073709551613 == some (.ancestor 0)
-- mir96-0432: select_rank
#guard mirScanFrom 0 18446744073709551614 [18446744073709551615, 1] == some (some (0))
-- mir96-0433: resample_one
#guard mirResample [18446744073709551615, 1] 18446744073709551614 == some (.ancestor 0)
-- mir96-0434: select_rank
#guard mirScanFrom 0 18446744073709551615 [18446744073709551615, 1] == some (some (1))
-- mir96-0435: resample_one
#guard mirResample [18446744073709551615, 1] 18446744073709551615 == some (.ancestor 1)
-- mir96-0436: select_rank
#guard mirScanFrom 0 0 [18446744073709551615, 2] == some (some (0))
-- mir96-0437: resample_one
#guard mirResample [18446744073709551615, 2] 0 == some (.weightOverflow)
-- mir96-0438: select_rank
#guard mirScanFrom 0 1 [18446744073709551615, 2] == some (some (0))
-- mir96-0439: resample_one
#guard mirResample [18446744073709551615, 2] 1 == some (.weightOverflow)
-- mir96-0440: select_rank
#guard mirScanFrom 0 2 [18446744073709551615, 2] == some (some (0))
-- mir96-0441: resample_one
#guard mirResample [18446744073709551615, 2] 2 == some (.weightOverflow)
-- mir96-0442: select_rank
#guard mirScanFrom 0 3 [18446744073709551615, 2] == some (some (0))
-- mir96-0443: resample_one
#guard mirResample [18446744073709551615, 2] 3 == some (.weightOverflow)
-- mir96-0444: select_rank
#guard mirScanFrom 0 4 [18446744073709551615, 2] == some (some (0))
-- mir96-0445: resample_one
#guard mirResample [18446744073709551615, 2] 4 == some (.weightOverflow)
-- mir96-0446: select_rank
#guard mirScanFrom 0 5 [18446744073709551615, 2] == some (some (0))
-- mir96-0447: resample_one
#guard mirResample [18446744073709551615, 2] 5 == some (.weightOverflow)
-- mir96-0448: select_rank
#guard mirScanFrom 0 18446744073709551613 [18446744073709551615, 2] == some (some (0))
-- mir96-0449: resample_one
#guard mirResample [18446744073709551615, 2] 18446744073709551613 == some (.weightOverflow)
-- mir96-0450: select_rank
#guard mirScanFrom 0 18446744073709551614 [18446744073709551615, 2] == some (some (0))
-- mir96-0451: resample_one
#guard mirResample [18446744073709551615, 2] 18446744073709551614 == some (.weightOverflow)
-- mir96-0452: select_rank
#guard mirScanFrom 0 18446744073709551615 [18446744073709551615, 2] == some (some (1))
-- mir96-0453: resample_one
#guard mirResample [18446744073709551615, 2] 18446744073709551615 == some (.weightOverflow)
-- mir96-0454: select_rank
#guard mirScanFrom 0 0 [0, 18446744073709551615, 18446744073709551615] == some (some (1))
-- mir96-0455: resample_one
#guard mirResample [0, 18446744073709551615, 18446744073709551615] 0 == some (.weightOverflow)
-- mir96-0456: select_rank
#guard mirScanFrom 0 1 [0, 18446744073709551615, 18446744073709551615] == some (some (1))
-- mir96-0457: resample_one
#guard mirResample [0, 18446744073709551615, 18446744073709551615] 1 == some (.weightOverflow)
-- mir96-0458: select_rank
#guard mirScanFrom 0 2 [0, 18446744073709551615, 18446744073709551615] == some (some (1))
-- mir96-0459: resample_one
#guard mirResample [0, 18446744073709551615, 18446744073709551615] 2 == some (.weightOverflow)
-- mir96-0460: select_rank
#guard mirScanFrom 0 3 [0, 18446744073709551615, 18446744073709551615] == some (some (1))
-- mir96-0461: resample_one
#guard mirResample [0, 18446744073709551615, 18446744073709551615] 3 == some (.weightOverflow)
-- mir96-0462: select_rank
#guard mirScanFrom 0 4 [0, 18446744073709551615, 18446744073709551615] == some (some (1))
-- mir96-0463: resample_one
#guard mirResample [0, 18446744073709551615, 18446744073709551615] 4 == some (.weightOverflow)
-- mir96-0464: select_rank
#guard mirScanFrom 0 5 [0, 18446744073709551615, 18446744073709551615] == some (some (1))
-- mir96-0465: resample_one
#guard mirResample [0, 18446744073709551615, 18446744073709551615] 5 == some (.weightOverflow)
-- mir96-0466: select_rank
#guard mirScanFrom 0 18446744073709551613 [0, 18446744073709551615, 18446744073709551615] == some (some (1))
-- mir96-0467: resample_one
#guard mirResample [0, 18446744073709551615, 18446744073709551615] 18446744073709551613 == some (.weightOverflow)
-- mir96-0468: select_rank
#guard mirScanFrom 0 18446744073709551614 [0, 18446744073709551615, 18446744073709551615] == some (some (1))
-- mir96-0469: resample_one
#guard mirResample [0, 18446744073709551615, 18446744073709551615] 18446744073709551614 == some (.weightOverflow)
-- mir96-0470: select_rank
#guard mirScanFrom 0 18446744073709551615 [0, 18446744073709551615, 18446744073709551615] == some (some (2))
-- mir96-0471: resample_one
#guard mirResample [0, 18446744073709551615, 18446744073709551615] 18446744073709551615 == some (.weightOverflow)
-- mir96-0472: select_rank
#guard mirScanFrom 0 0 [0, 0] == some (none)
-- mir96-0473: resample_one
#guard mirResample [0, 0] 0 == some (.zeroTotal)
-- mir96-0474: select_rank
#guard mirScanFrom 0 1 [0, 0] == some (none)
-- mir96-0475: resample_one
#guard mirResample [0, 0] 1 == some (.zeroTotal)
-- mir96-0476: select_rank
#guard mirScanFrom 0 2 [0, 0] == some (none)
-- mir96-0477: resample_one
#guard mirResample [0, 0] 2 == some (.zeroTotal)
-- mir96-0478: select_rank
#guard mirScanFrom 0 3 [0, 0] == some (none)
-- mir96-0479: resample_one
#guard mirResample [0, 0] 3 == some (.zeroTotal)
-- mir96-0480: select_rank
#guard mirScanFrom 0 4 [0, 0] == some (none)
-- mir96-0481: resample_one
#guard mirResample [0, 0] 4 == some (.zeroTotal)
-- mir96-0482: select_rank
#guard mirScanFrom 0 5 [0, 0] == some (none)
-- mir96-0483: resample_one
#guard mirResample [0, 0] 5 == some (.zeroTotal)
-- mir96-0484: select_rank
#guard mirScanFrom 0 18446744073709551613 [0, 0] == some (none)
-- mir96-0485: resample_one
#guard mirResample [0, 0] 18446744073709551613 == some (.zeroTotal)
-- mir96-0486: select_rank
#guard mirScanFrom 0 18446744073709551614 [0, 0] == some (none)
-- mir96-0487: resample_one
#guard mirResample [0, 0] 18446744073709551614 == some (.zeroTotal)
-- mir96-0488: select_rank
#guard mirScanFrom 0 18446744073709551615 [0, 0] == some (none)
-- mir96-0489: resample_one
#guard mirResample [0, 0] 18446744073709551615 == some (.zeroTotal)
-- mir96-0490: bounded_rank
#guard mirRank (BitVec.ofNat 128 0) 0 == some (.invalidBound)
-- mir96-0491: bounded_rank
#guard mirRank (BitVec.ofNat 128 0) 1 == some (.invalidBound)
-- mir96-0492: bounded_rank
#guard mirRank (BitVec.ofNat 128 0) 2 == some (.invalidBound)
-- mir96-0493: bounded_rank
#guard mirRank (BitVec.ofNat 128 0) 18446744073709551614 == some (.invalidBound)
-- mir96-0494: bounded_rank
#guard mirRank (BitVec.ofNat 128 0) 18446744073709551615 == some (.invalidBound)
-- mir96-0495: bounded_rank
#guard mirRank (BitVec.ofNat 128 1) 0 == some (.rank 0)
-- mir96-0496: bounded_rank
#guard mirRank (BitVec.ofNat 128 1) 1 == some (.rank 0)
-- mir96-0497: bounded_rank
#guard mirRank (BitVec.ofNat 128 1) 2 == some (.rank 0)
-- mir96-0498: bounded_rank
#guard mirRank (BitVec.ofNat 128 1) 18446744073709551614 == some (.rank 0)
-- mir96-0499: bounded_rank
#guard mirRank (BitVec.ofNat 128 1) 18446744073709551615 == some (.rank 0)
-- mir96-0500: bounded_rank
#guard mirRank (BitVec.ofNat 128 2) 0 == some (.rank 0)
-- mir96-0501: bounded_rank
#guard mirRank (BitVec.ofNat 128 2) 1 == some (.rank 1)
-- mir96-0502: bounded_rank
#guard mirRank (BitVec.ofNat 128 2) 2 == some (.rank 0)
-- mir96-0503: bounded_rank
#guard mirRank (BitVec.ofNat 128 2) 18446744073709551614 == some (.rank 0)
-- mir96-0504: bounded_rank
#guard mirRank (BitVec.ofNat 128 2) 18446744073709551615 == some (.rank 1)
-- mir96-0505: bounded_rank
#guard mirRank (BitVec.ofNat 128 3) 0 == some (.rank 0)
-- mir96-0506: bounded_rank
#guard mirRank (BitVec.ofNat 128 3) 1 == some (.rank 1)
-- mir96-0507: bounded_rank
#guard mirRank (BitVec.ofNat 128 3) 2 == some (.rank 2)
-- mir96-0508: bounded_rank
#guard mirRank (BitVec.ofNat 128 3) 18446744073709551614 == some (.rank 2)
-- mir96-0509: bounded_rank
#guard mirRank (BitVec.ofNat 128 3) 18446744073709551615 == some (.retry)
-- mir96-0510: bounded_rank
#guard mirRank (BitVec.ofNat 128 5) 0 == some (.rank 0)
-- mir96-0511: bounded_rank
#guard mirRank (BitVec.ofNat 128 5) 1 == some (.rank 1)
-- mir96-0512: bounded_rank
#guard mirRank (BitVec.ofNat 128 5) 2 == some (.rank 2)
-- mir96-0513: bounded_rank
#guard mirRank (BitVec.ofNat 128 5) 18446744073709551614 == some (.rank 4)
-- mir96-0514: bounded_rank
#guard mirRank (BitVec.ofNat 128 5) 18446744073709551615 == some (.retry)
-- mir96-0515: bounded_rank
#guard mirRank (BitVec.ofNat 128 7) 0 == some (.rank 0)
-- mir96-0516: bounded_rank
#guard mirRank (BitVec.ofNat 128 7) 1 == some (.rank 1)
-- mir96-0517: bounded_rank
#guard mirRank (BitVec.ofNat 128 7) 2 == some (.rank 2)
-- mir96-0518: bounded_rank
#guard mirRank (BitVec.ofNat 128 7) 18446744073709551613 == some (.rank 6)
-- mir96-0519: bounded_rank
#guard mirRank (BitVec.ofNat 128 7) 18446744073709551614 == some (.retry)
-- mir96-0520: bounded_rank
#guard mirRank (BitVec.ofNat 128 7) 18446744073709551615 == some (.retry)
-- mir96-0521: bounded_rank
#guard mirRank (BitVec.ofNat 128 4294967296) 0 == some (.rank 0)
-- mir96-0522: bounded_rank
#guard mirRank (BitVec.ofNat 128 4294967296) 1 == some (.rank 1)
-- mir96-0523: bounded_rank
#guard mirRank (BitVec.ofNat 128 4294967296) 2 == some (.rank 2)
-- mir96-0524: bounded_rank
#guard mirRank (BitVec.ofNat 128 4294967296) 18446744073709551614 == some (.rank 4294967294)
-- mir96-0525: bounded_rank
#guard mirRank (BitVec.ofNat 128 4294967296) 18446744073709551615 == some (.rank 4294967295)
-- mir96-0526: bounded_rank
#guard mirRank (BitVec.ofNat 128 9223372036854775809) 0 == some (.rank 0)
-- mir96-0527: bounded_rank
#guard mirRank (BitVec.ofNat 128 9223372036854775809) 1 == some (.rank 1)
-- mir96-0528: bounded_rank
#guard mirRank (BitVec.ofNat 128 9223372036854775809) 2 == some (.rank 2)
-- mir96-0529: bounded_rank
#guard mirRank (BitVec.ofNat 128 9223372036854775809) 9223372036854775808 == some (.rank 9223372036854775808)
-- mir96-0530: bounded_rank
#guard mirRank (BitVec.ofNat 128 9223372036854775809) 9223372036854775809 == some (.retry)
-- mir96-0531: bounded_rank
#guard mirRank (BitVec.ofNat 128 9223372036854775809) 18446744073709551614 == some (.retry)
-- mir96-0532: bounded_rank
#guard mirRank (BitVec.ofNat 128 9223372036854775809) 18446744073709551615 == some (.retry)
-- mir96-0533: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551615) 0 == some (.rank 0)
-- mir96-0534: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551615) 1 == some (.rank 1)
-- mir96-0535: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551615) 2 == some (.rank 2)
-- mir96-0536: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551615) 18446744073709551614 == some (.rank 18446744073709551614)
-- mir96-0537: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551615) 18446744073709551615 == some (.retry)
-- mir96-0538: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551616) 0 == some (.rank 0)
-- mir96-0539: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551616) 1 == some (.rank 1)
-- mir96-0540: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551616) 2 == some (.rank 2)
-- mir96-0541: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551616) 18446744073709551614 == some (.rank 18446744073709551614)
-- mir96-0542: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551616) 18446744073709551615 == some (.rank 18446744073709551615)
-- mir96-0543: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551617) 0 == some (.invalidBound)
-- mir96-0544: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551617) 1 == some (.invalidBound)
-- mir96-0545: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551617) 2 == some (.invalidBound)
-- mir96-0546: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551617) 18446744073709551614 == some (.invalidBound)
-- mir96-0547: bounded_rank
#guard mirRank (BitVec.ofNat 128 18446744073709551617) 18446744073709551615 == some (.invalidBound)
-- mir96-0548: bounded_rank
#guard mirRank (BitVec.ofNat 128 340282366920938463463374607431768211455) 0 == some (.invalidBound)
-- mir96-0549: bounded_rank
#guard mirRank (BitVec.ofNat 128 340282366920938463463374607431768211455) 1 == some (.invalidBound)
-- mir96-0550: bounded_rank
#guard mirRank (BitVec.ofNat 128 340282366920938463463374607431768211455) 2 == some (.invalidBound)
-- mir96-0551: bounded_rank
#guard mirRank (BitVec.ofNat 128 340282366920938463463374607431768211455) 18446744073709551614 == some (.invalidBound)
-- mir96-0552: bounded_rank
#guard mirRank (BitVec.ofNat 128 340282366920938463463374607431768211455) 18446744073709551615 == some (.invalidBound)
-- mir96-0553: pack_pair
#guard mirPack 0 0 0 == none
-- mir96-0554: pack_pair
#guard mirPack 1 0 0 == some (0)
-- mir96-0555: pack_pair
#guard mirPack 1 18446744073709551615 0 == some (18446744073709551615)
-- mir96-0556: pack_pair
#guard mirPack 1 1 1 == none
-- mir96-0557: pack_pair
#guard mirPack 2 9223372036854775807 1 == some (18446744073709551615)
-- mir96-0558: pack_pair
#guard mirPack 2 9223372036854775808 0 == none
-- mir96-0559: pack_pair
#guard mirPack 3 6148914691236517205 0 == some (18446744073709551615)
-- mir96-0560: pack_pair
#guard mirPack 3 6148914691236517205 1 == none
-- mir96-0561: pack_pair
#guard mirPack 4294967296 4294967295 4294967295 == some (18446744073709551615)
-- mir96-0562: pack_pair
#guard mirPack 18446744073709551615 1 0 == some (18446744073709551615)
-- mir96-0563: pack_pair
#guard mirPack 18446744073709551615 1 1 == none
-- mir96-0564: pack_pair
#guard mirPack 18446744073709551615 2 0 == none
-- mir96-0565: pack_pair
#guard mirPack 18446744073709551615 0 18446744073709551615 == none
-- mir96-0566: encode_address
#guard mirEncode ⟨0,0,0,0,0⟩ == some ⟨0,0,0,0⟩
-- mir96-0567: decode_address
#guard mirDecode ⟨0,0,0,0⟩ == ⟨0,0,0,0,0⟩
-- mir96-0568: encode_address
#guard mirEncode ⟨18446744073709551615,4294967295,18446744073709551615,4294967295,18446744073709551615⟩ == some ⟨18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615⟩
-- mir96-0569: decode_address
#guard mirDecode ⟨18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615⟩ == ⟨18446744073709551615,4294967295,18446744073709551615,4294967295,18446744073709551615⟩
-- mir96-0570: encode_address
#guard mirEncode ⟨1,2,3,4,5⟩ == some ⟨1,8589934596,3,5⟩
-- mir96-0571: decode_address
#guard mirDecode ⟨1,8589934596,3,5⟩ == ⟨1,2,3,4,5⟩
-- mir96-0572: encode_address
#guard mirEncode ⟨1,2,3,5,5⟩ == some ⟨1,8589934597,3,5⟩
-- mir96-0573: decode_address
#guard mirDecode ⟨1,8589934597,3,5⟩ == ⟨1,2,3,5,5⟩
-- mir96-0574: encode_address
#guard mirEncode ⟨1,3,3,4,5⟩ == some ⟨1,12884901892,3,5⟩
-- mir96-0575: decode_address
#guard mirDecode ⟨1,12884901892,3,5⟩ == ⟨1,3,3,4,5⟩
-- mir96-0576: encode_address
#guard mirEncode ⟨18446744073709551615,0,1,4294967295,0⟩ == some ⟨18446744073709551615,4294967295,1,0⟩
-- mir96-0577: decode_address
#guard mirDecode ⟨18446744073709551615,4294967295,1,0⟩ == ⟨18446744073709551615,0,1,4294967295,0⟩
-- mir96-0578: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 0)
-- mir96-0579: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 1)
-- mir96-0580: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 2)
-- mir96-0581: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 18446744073709551615)
-- mir96-0582: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 18446744073709551616) == some (BitVec.ofNat 128 18446744073709551616)
-- mir96-0583: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211454) == some (BitVec.ofNat 128 340282366920938463463374607431768211454)
-- mir96-0584: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) == some (BitVec.ofNat 128 340282366920938463463374607431768211455)
-- mir96-0585: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 1)
-- mir96-0586: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 2)
-- mir96-0587: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 3)
-- mir96-0588: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 18446744073709551616)
-- mir96-0589: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 18446744073709551616) == some (BitVec.ofNat 128 18446744073709551617)
-- mir96-0590: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211454) == some (BitVec.ofNat 128 340282366920938463463374607431768211455)
-- mir96-0591: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0592: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 2)
-- mir96-0593: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 3)
-- mir96-0594: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 4)
-- mir96-0595: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 18446744073709551617)
-- mir96-0596: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 18446744073709551616) == some (BitVec.ofNat 128 18446744073709551618)
-- mir96-0597: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0598: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0599: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 18446744073709551615)
-- mir96-0600: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 18446744073709551616)
-- mir96-0601: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 18446744073709551617)
-- mir96-0602: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 36893488147419103230)
-- mir96-0603: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 18446744073709551616) == some (BitVec.ofNat 128 36893488147419103231)
-- mir96-0604: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0605: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0606: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 18446744073709551616)
-- mir96-0607: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 18446744073709551617)
-- mir96-0608: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 18446744073709551618)
-- mir96-0609: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 36893488147419103231)
-- mir96-0610: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 18446744073709551616) == some (BitVec.ofNat 128 36893488147419103232)
-- mir96-0611: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0612: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0613: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 340282366920938463463374607431768211454)
-- mir96-0614: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 340282366920938463463374607431768211455)
-- mir96-0615: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 2) == none
-- mir96-0616: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 18446744073709551615) == none
-- mir96-0617: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 18446744073709551616) == none
-- mir96-0618: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0619: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0620: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 340282366920938463463374607431768211455)
-- mir96-0621: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) == none
-- mir96-0622: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 2) == none
-- mir96-0623: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 18446744073709551615) == none
-- mir96-0624: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 18446744073709551616) == none
-- mir96-0625: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0626: checkedAddBV
#guard checkedAddBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0627: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 0)
-- mir96-0628: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 0)
-- mir96-0629: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 0)
-- mir96-0630: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 0)
-- mir96-0631: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 18446744073709551616) == some (BitVec.ofNat 128 0)
-- mir96-0632: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211454) == some (BitVec.ofNat 128 0)
-- mir96-0633: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 0) (BitVec.ofNat 128 340282366920938463463374607431768211455) == some (BitVec.ofNat 128 0)
-- mir96-0634: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 0)
-- mir96-0635: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 1)
-- mir96-0636: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 2)
-- mir96-0637: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 18446744073709551615)
-- mir96-0638: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 18446744073709551616) == some (BitVec.ofNat 128 18446744073709551616)
-- mir96-0639: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211454) == some (BitVec.ofNat 128 340282366920938463463374607431768211454)
-- mir96-0640: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 1) (BitVec.ofNat 128 340282366920938463463374607431768211455) == some (BitVec.ofNat 128 340282366920938463463374607431768211455)
-- mir96-0641: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 0)
-- mir96-0642: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 2)
-- mir96-0643: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 4)
-- mir96-0644: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 36893488147419103230)
-- mir96-0645: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 18446744073709551616) == some (BitVec.ofNat 128 36893488147419103232)
-- mir96-0646: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0647: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 2) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0648: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 0)
-- mir96-0649: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 18446744073709551615)
-- mir96-0650: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 36893488147419103230)
-- mir96-0651: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 340282366920938463426481119284349108225)
-- mir96-0652: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 18446744073709551616) == some (BitVec.ofNat 128 340282366920938463444927863358058659840)
-- mir96-0653: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0654: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551615) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0655: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 0)
-- mir96-0656: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 18446744073709551616)
-- mir96-0657: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 2) == some (BitVec.ofNat 128 36893488147419103232)
-- mir96-0658: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 18446744073709551615) == some (BitVec.ofNat 128 340282366920938463444927863358058659840)
-- mir96-0659: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 18446744073709551616) == none
-- mir96-0660: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0661: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 18446744073709551616) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0662: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 0)
-- mir96-0663: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 340282366920938463463374607431768211454)
-- mir96-0664: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 2) == none
-- mir96-0665: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 18446744073709551615) == none
-- mir96-0666: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 18446744073709551616) == none
-- mir96-0667: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0668: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211454) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0669: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 0) == some (BitVec.ofNat 128 0)
-- mir96-0670: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 1) == some (BitVec.ofNat 128 340282366920938463463374607431768211455)
-- mir96-0671: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 2) == none
-- mir96-0672: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 18446744073709551615) == none
-- mir96-0673: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 18446744073709551616) == none
-- mir96-0674: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211454) == none
-- mir96-0675: checkedMulBV
#guard checkedMulBV (BitVec.ofNat 128 340282366920938463463374607431768211455) (BitVec.ofNat 128 340282366920938463463374607431768211455) == none
-- mir96-0676: scan_boundary
#guard mirScanFrom 18446744073709551615 0 [] == some (none)
-- mir96-0677: scan_boundary
#guard mirScanFrom 18446744073709551615 0 [1] == none
-- mir96-0678: scan_boundary
#guard mirScanFrom 18446744073709551614 0 [1] == some (some (18446744073709551614))
-- mir96-0679: scan_boundary
#guard mirScanFrom 18446744073709551614 0 [0, 1] == none
-- mir96-0680: scan_boundary
#guard mirScanFrom 18446744073709551613 0 [0, 1] == some (some (18446744073709551614))
-- mir96-0681: scan_boundary
#guard mirScanFrom 0 18446744073709551615 [0, 0] == some (none)
-- mir96-0682: accumulate_boundary
#guard mirAccumulate (BitVec.ofNat 128 0) [] == some (some (0))
-- mir96-0683: accumulate_boundary
#guard mirAccumulate (BitVec.ofNat 128 18446744073709551616) [0] == some (some (18446744073709551616))
-- mir96-0684: accumulate_boundary
#guard mirAccumulate (BitVec.ofNat 128 18446744073709551616) [1] == some (none)
-- mir96-0685: accumulate_boundary
#guard mirAccumulate (BitVec.ofNat 128 18446744073709551615) [1] == some (some (18446744073709551616))
-- mir96-0686: accumulate_boundary
#guard mirAccumulate (BitVec.ofNat 128 18446744073709551615) [2] == some (none)
-- mir96-0687: accumulate_boundary
#guard mirAccumulate (BitVec.ofNat 128 340282366920938463463374607431768211455) [1] == none
-- mir96-0688: accumulate_boundary
#guard mirAccumulate (BitVec.ofNat 128 340282366920938463463374607431768211454) [1] == some (none)

end AxiomInfer.L4Campaign.Round96

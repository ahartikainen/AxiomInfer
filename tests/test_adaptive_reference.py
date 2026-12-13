"""Independent exact reference fixture and transition checks."""
import json
import unittest
from fractions import Fraction as F
from decimal import Decimal, localcontext
from tools import adaptive_reference_cases as a


class AdaptiveReferenceTests(unittest.TestCase):
    def test_fixture_inventory(self):
        code,data=a.build()
        self.assertEqual(a.TEST.read_text(),code)
        self.assertEqual(a.DATA.read_text(),data)
        rows=json.loads(data)['cases']
        self.assertEqual(len(rows),len({x['id'] for x in rows}))
        self.assertEqual(len(rows),sum(x.startswith('#guard ') for x in code.splitlines()))

    def test_independent_exp_accuracy(self):
        with localcontext() as ctx:
            ctx.prec=60
            for i in range(-16,17):
                x=F(i,4); y=a.exp_mid(x)
                self.assertIsNotNone(y)
                real=(Decimal(x.numerator)/Decimal(x.denominator)).exp()
                self.assertLessEqual(abs(Decimal(y.numerator)/Decimal(y.denominator)-real),Decimal(1)/128)

    def test_mass_reversal(self):
        for h in (F(1,8),F(-1,4),F(2)):
            for m in (F(1,4),F(1),F(3)):
                x=(F(2),F(-1)); self.assertEqual(a.mass_matrix(a.mass_matrix(x,h,m),-h,m),x)

    def test_warmup_and_failure(self):
        g=[(F(1),F(1,2),False),(F(2),F(1,3),True)]
        xs=[(F(1),F(-1)),(F(-1),F(-1,2)),(F(1,2),F(-1))]
        x,y=a.run(F(-1,4),g,xs,2),a.run(F(-1,4),g,xs,3)
        self.assertEqual(x[2:10],y[2:10]);self.assertEqual(x[-2],[])
        self.assertEqual(len(y[-2]),1);self.assertIsNone(a.run(0,g,xs,4))
        self.assertIsNone(a.run(0,g,[(F(1),F(0))],1))

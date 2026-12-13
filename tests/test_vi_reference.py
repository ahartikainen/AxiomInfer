"""Independent exact reference fixtures and fail-closed axiom inventory."""
import json
import re
import unittest
from fractions import Fraction as F

from tools import vi_reference_cases as c
from tools import audit_vi_reference as a


class VIReferenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.code, cls.raw = c.build()
        cls.rows = json.loads(cls.raw)['cases']
        cls.models = c.models()

    def test_generated_files(self):
        self.assertEqual((c.ROOT/c.TEST).read_text(),self.code)
        self.assertEqual((c.ROOT/c.DATA).read_text(),self.raw)
        self.assertEqual(re.findall(r'(?m)^-- (vi84-\d+):',self.code),[r['id'] for r in self.rows])
        self.assertEqual(len(self.rows),len(re.findall(r'(?m)^#guard ',self.code)))

    def test_exact_polynomial_derivative(self):
        self.assertEqual(c.exact_poly_derivative(lambda t: F(7)*t**4-F(11)*t**3+F(2)*t*t-F(5,3)*t+9),F(-5,3))

    def test_frozen_target_derivatives(self):
        for name,model in zip(['correlatedGaussian','coupledQuartic'],self.models,strict=True):
            x,y=map(F,model['position'])
            for i,expected in enumerate(model['expected']['gradient']):
                g=c.exact_poly_derivative(lambda t:c.density(name,(x+t,y) if i==0 else (x,y+t),self.models))
                self.assertEqual(g,F(expected))

    def test_both_families_fit(self):
        for f in ('meanField','fullRank'):
            rows=[r for r in self.rows if r['kind']=='gaussian_fit' and r['input'][0]==f and r['input'][2]==128]
            self.assertEqual(len(rows),3)
            target=(F(1,2),F(0),F(1,3)) if f=='meanField' else (F(3,5),F(-1,5),F(2,5))
            for row in rows:
                s=tuple(map(F,row['expected'][1][0]))
                self.assertEqual(row['expected'][1][1],128)
                self.assertTrue(c.valid(f,s))
                self.assertLess(max(abs(v-w) for v,w in zip(c.cov(s),target,strict=True)),F(1,100000))
                self.assertLess(c.gap_upper(f,s,self.models),F(1,100000000))

    def test_same_address_retry_and_invalid_paths(self):
        st=(c.p(0,0,1,0,1),2);es=c.ASYM[:1];tol=F(1,65536)
        low=(2,F(1,32),es,tol,[0]);high=(2,F(1,32),es,tol,[0,20])
        self.assertEqual(c.step_oracle('coupledQuartic','meanField',st,low,self.models),('unresolved',))
        res=c.step_oracle('coupledQuartic','meanField',st,high,self.models)
        self.assertEqual(res[0],'ok');self.assertEqual(res[2],20)
        self.assertEqual(c.step_oracle('coupledQuartic','meanField',res[1],high,self.models),('invalid',))
        self.assertEqual(c.run_oracle('coupledQuartic','meanField',st,[low,high],self.models),('unresolved',))

    def test_negative_floor_and_audit(self):
        self.assertEqual(c.propose(c.p('-1/3','1/3'),2),(F(-1,2),F(1,4)))
        good="'AxiomInfer.VIReference.example' depends on axioms: [propext, Classical.choice, Quot.sound]"
        self.assertEqual(len(a.axiom_inventory(good,['example'])),1)
        for bad in ('',good+'\n'+good,good.replace('propext','sorryAx'),good.replace('VIReference','Other')):
            with self.assertRaises(ValueError): a.axiom_inventory(bad,['example'])


if __name__=='__main__':unittest.main()

import json
import re
import unittest
from fractions import Fraction as F

from tools import finite_reference_cases as c
from tools import audit_finite_reference as audit


class FiniteReferenceTests(unittest.TestCase):
    def test_generation(self):
        code, data = c.build()
        self.assertEqual((c.ROOT/c.TEST).read_text(), code)
        self.assertEqual((c.ROOT/c.DATA).read_text(), data)
        rows=json.loads(data)['cases']
        self.assertEqual(re.findall(r'(?m)^-- (bootstrap-\d+):',code),[r['id'] for r in rows])
        self.assertEqual(len(rows),len(re.findall(r'(?m)^#guard ',code)))

    def test_frozen_model(self):
        _,raw=c.build(); fixture=json.loads(raw);model=fixture['model']
        p=F(model['initial'][1]);m=tuple(F(r[1]) for r in model['transition']);ws=[tuple(map(F,w)) for w in model['observation_likelihoods']]
        ss=[(w,m if k<len(ws)-1 else None) for k,w in enumerate(ws)]
        a,b=c.forward(p,ss)
        self.assertEqual((a,b),tuple(map(F,model['expected']['unnormalized_final'])))
        self.assertEqual((a/(a+b),b/(a+b)),tuple(map(F,model['expected']['posterior_final'])))
        for n in (1,2,3):
            v=c.summary(c.count_law(p,n,ss),n)
            self.assertEqual(v[0],1);self.assertEqual(v[1],a+b);self.assertEqual(v[3],b)
            self.assertGreaterEqual(v[-2],0);self.assertGreaterEqual(v[-1],0)

    def test_independent_single_stage_binomial_variance(self):
        # Constant likelihood 1 and mutation-free terminal resampling;
        # initial binomial followed by a conditional binomial resample.
        for n in (1,2,3,7):
            p=F(2,5)
            v=c.summary(c.count_law(p,n,[((F(1),F(1)),None)]),n)
            self.assertEqual(v[1],1);self.assertEqual(v[-2],0)
            self.assertEqual(v[-1],p*(1-p)*(2*n-1)/(n*n))

    def test_extinction_and_impossible_events(self):
        ss=[((F(0),F(0)),None)]
        for n in (1,2,3):
            v=c.summary(c.count_law(F(1,3),n,ss),n)
            self.assertEqual(v[1],0);self.assertEqual(v[6],1);self.assertEqual(v[7],1)
        self.assertEqual(c.run_oracle(ss,[0,1],F(1),5,[[]]),('extinct',6))
        self.assertIsNone(c.run_oracle(ss,[0,1],F(1),5,[[(0,0),(1,1)]]))

    def test_axiom_audit_rejects_missing_duplicate_and_sorry(self):
        good="'AxiomInfer.FiniteReference.test' depends on axioms: [propext, Quot.sound]"
        self.assertEqual(len(audit.axiom_inventory(good,['test'])),1)
        for log in ('',good+'\n'+good,good.replace('propext','sorryAx')):
            with self.assertRaises(ValueError): audit.axiom_inventory(log,['test'])


if __name__=='__main__': unittest.main()

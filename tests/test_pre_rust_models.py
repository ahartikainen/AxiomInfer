"""Independent analytic golden-model checks, not execution of an inference backend."""
from fractions import Fraction as F
from itertools import product
import json
from math import prod
from pathlib import Path
import unittest

ROOT=Path(__file__).resolve().parents[1]


def vector(xs):
    return list(map(F,xs))


def matrix(xs):
    return list(map(vector,xs))


def mv(a,x):
    return [sum(ai*xi for ai,xi in zip(row,x,strict=True)) for row in a]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


class ModelFixtureTests(unittest.TestCase):
    def setUp(self):
        self.fixture=json.loads((ROOT/'verification/pre-rust/models.json').read_text())
        self.models={m['id']:m for m in self.fixture['models']}

    def test_inventory_and_protocol(self):
        self.assertEqual(len(self.models),len(self.fixture['models']))
        self.assertEqual(len(self.models),6)
        self.assertEqual(self.fixture['statistical_protocol']['status'],'planned_pending_executable_complete_reference')
        self.assertEqual(set(self.fixture['statistical_protocol']['required_models']),
            {m['id'] for m in json.loads((ROOT/'benchmarks/models.json').read_text())['models']})

    def test_correlated_and_stiff_gaussian(self):
        for model in self.models.values():
            if model['kind']!='precision_gaussian': continue
            with self.subTest(model=model['id']):
                e=model['expected']; a=matrix(model['precision']); cov=matrix(e['covariance'])
                d=[x-y for x,y in zip(vector(model['position']),vector(model['mean']),strict=True)]
                self.assertEqual(-dot(d,mv(a,d))/2,F(e['unnormalized_log_density']))
                self.assertEqual([-v for v in mv(a,d)],vector(e['gradient']))
                h=[[-v for v in row] for row in a]
                self.assertEqual(h,matrix(e['hessian']))
                self.assertEqual(mv(h,vector(model['direction'])),vector(e['hvp']))
                self.assertEqual([[dot(row,col) for col in zip(*cov)] for row in a],[[1,0],[0,1]])
                self.assertGreater(a[0][0]*a[1][1]-a[0][1]*a[1][0],0)

    def test_beta_posterior(self):
        m=self.models['bernoulli_beta_7_of_10']; e=m['expected']
        a,b=m['alpha']+m['successes'],m['beta']+m['failures']
        self.assertEqual((a,b),(e['posterior_alpha'],e['posterior_beta']))
        self.assertEqual(F(a,a+b),F(e['mean']))
        self.assertEqual(F(a*b,(a+b)**2*(a+b+1)),F(e['variance']))
        # Sequential predictive law, distinct from the rising-factorial oracle.
        z=F(1); alpha,beta=m['alpha'],m['beta']
        for y in [1]*m['successes']+[0]*m['failures']:
            z*=F(alpha if y else beta,alpha+beta)
            alpha+=y; beta+=1-y
        self.assertEqual(z,F(e['ordered_data_evidence']))

    def test_hmm_forward_algorithm_against_enumeration(self):
        m=self.models['two_state_hmm']; e=m['expected']
        pi=vector(m['initial']); a=matrix(m['transition']); obs=matrix(m['observation_likelihoods'])
        self.assertEqual(sum(pi),1)
        self.assertTrue(all(sum(row)==1 and min(row)>=0 for row in a))
        w=[x*y for x,y in zip(pi,obs[0],strict=True)]
        for g in obs[1:]:
            w=[g[j]*sum(w[i]*a[i][j] for i in range(len(pi))) for j in range(len(pi))]
        self.assertEqual(w,vector(e['unnormalized_final']))
        self.assertEqual(sum(w),F(e['evidence']))
        self.assertEqual([x/sum(w) for x in w],vector(e['posterior_final']))
        self.assertEqual(sum(vector(e['posterior_final'])),1)

    def test_rosenbrock_derivatives(self):
        m=self.models['rosenbrock_2d']; e=m['expected']; x,y=vector(m['position'])
        f=lambda x,y: 100*(y-x*x)**2+(1-x)**2
        self.assertEqual(f(x,y),e['objective'])
        self.assertEqual(f(*e['optimum']),0)
        g=[-400*x*(y-x*x)+2*(x-1),200*(y-x*x)]
        h=[[1200*x*x-400*y+2,-400*x],[-400*x,200]]
        self.assertEqual(g,vector(e['gradient'])); self.assertEqual(h,matrix(e['hessian']))
        self.assertEqual(mv(h,vector(m['direction'])),vector(e['hvp']))

    def test_coupled_quartic_derivatives(self):
        m=self.models['coupled_quartic_2d']; e=m['expected']; x,y=vector(m['position'])
        self.assertEqual(-(x**4/4+y*y/2+x*y/2),F(e['unnormalized_log_density']))
        g=[-x**3-y/2,-y-x/2]; h=[[-3*x*x,F(-1,2)],[F(-1,2),-1]]
        self.assertEqual(g,vector(e['gradient'])); self.assertEqual(h,matrix(e['hessian']))
        self.assertEqual(mv(h,vector(m['direction'])),vector(e['hvp']))
        self.assertEqual(-6*x,e['third_xxx'])


if __name__=='__main__': unittest.main()

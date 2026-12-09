"""Independent numerical and exact arithmetic regression checks, not Lean proofs."""
from fractions import Fraction as F
from itertools import product
import math
import unittest


def select(weights, u):
    r = u*sum(weights)
    prefix = F(0)
    for i, w in enumerate(weights):
        if prefix <= r < prefix+w:
            return i
        prefix += w
    return None


class Round9Contracts(unittest.TestCase):
    def test_half_open_cells(self):
        for ws in product(range(4), repeat=3):
            total = sum(ws)
            if total == 0:
                self.assertIsNone(select(ws,F(0)))
                continue
            draws = [select(ws,F(i,total)) for i in range(total)]
            self.assertEqual([draws.count(j) for j in range(3)],list(ws))
            self.assertIsNone(select(ws,F(1)))

    def test_real_mh_cross_multiply(self):
        for a,b,i in product(range(7),range(7),range(12)):
            u = F(i,12)
            alpha = min(F(1),F(b,a)) if a else F(0)
            self.assertEqual(u < alpha, bool(a and u*a < b))
            self.assertEqual(a*alpha,min(a,b))

    def test_softabs_global_bounds(self):
        for alpha,x in product((0.01,0.1,1.,2.,10.),(-100.,-1.,-1e-8,0.,1e-8,1.,100.)):
            v = x/math.tanh(alpha*x) if x else 1/alpha
            self.assertGreaterEqual(v+1e-10,1/(2*alpha))
            self.assertGreaterEqual(v+1e-10,1/alpha-abs(x))
            self.assertLessEqual(v,1/alpha+abs(x)+1e-10)

    def test_conditional_gaussian_factor(self):
        for q,p,alpha in product((-2.,0.,1.),(-3.,0.,2.),(0.5,2.)):
            # Example Hessian lambda=3*q*q for a quartic potential.
            l = 3*q*q
            mass = l/math.tanh(alpha*l) if l else 1/alpha
            U = q**4/4
            logp = -U-0.5*math.log(2*math.pi*mass)-p*p/(2*mass)
            H = U+0.5*math.log(mass)+p*p/(2*mass)
            self.assertAlmostEqual(logp,-H-0.5*math.log(2*math.pi))

    def test_softabs_derivative_at_zero(self):
        for alpha in (0.25,1.,4.):
            h = 1e-6
            f = lambda x: x/math.tanh(alpha*x)
            self.assertEqual((f(h)-f(-h))/(2*h),0.)
            self.assertAlmostEqual(f(h),1/alpha,places=9)


if __name__ == '__main__':
    unittest.main()

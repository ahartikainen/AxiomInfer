"""Independent checks of round-10 mathematical formulas (not formal proofs)."""
from fractions import Fraction as F
from itertools import product
import math
import unittest


class Round10Contracts(unittest.TestCase):
    def test_asymmetric_mh_pair_flux(self):
        for wx, wy, qxy, qyx in product(range(5), repeat=4):
            a, b = wx*qxy, wy*qyx
            ax = min(F(1), F(b, a)) if a else F(0)
            ay = min(F(1), F(a, b)) if b else F(0)
            self.assertEqual(a*ax, b*ay)
            self.assertEqual(a*ax, min(a,b))

    def test_gaussian_accepted_density(self):
        mass = math.sqrt(2*math.pi)*math.exp(-0.5)/2
        self.assertTrue(0 < mass < 1)
        for x in (-30.,-8.,-3.,-1.,-0.1,0.,0.1,1.,3.,8.,30.):
            # Compare log densities to retain sensitivity in extreme tails.
            lhs = -abs(x)-math.log(2)-0.5*(abs(x)-1)**2
            rhs = math.log(mass)-0.5*math.log(2*math.pi)-0.5*x*x
            self.assertAlmostEqual(lhs,rhs,places=11)
        for u in (0.001,0.2,0.5,0.99,1.):
            r = -math.log(u)
            self.assertAlmostEqual(math.exp(-r),u)

    def test_real_smc_extinction_identity(self):
        mutation = ((F(1,3),F(2,3)),(F(3,4),F(1,4)))
        n = 2
        for pop in product(range(2),repeat=n):
            for weights in product((F(0),F(1,3),F(7,5)),repeat=2):
                factor = sum(weights[x] for x in pop)/n
                fk = [sum(weights[x]*mutation[x][y] for x in pop)/n for y in range(2)]
                law = [[fk[y]/factor if factor else F(x==y) for y in range(2)] for x in pop]
                self.assertEqual([sum(row) for row in law],[1,1])
                for y in range(2):
                    result = sum(math.prod(law[i][out[i]] for i in range(n))*F(out.count(y),n)
                                 for out in product(range(2),repeat=n))
                    self.assertEqual(factor*result,fk[y])

    def test_dense_spectral_inverse(self):
        # Exactly orthogonal rational rotation, with two distinct eigenvalues.
        u = ((F(3,5),F(-4,5)),(F(4,5),F(3,5)))
        s = (F(2),F(7,3))
        p = (F(5,2),F(-7))
        a = [[sum(u[i][k]*s[k]*u[j][k] for k in range(2)) for j in range(2)] for i in range(2)]
        z = [sum(u[i][k]*sum(u[j][k]*p[j] for j in range(2))/s[k] for k in range(2)) for i in range(2)]
        self.assertEqual(tuple(sum(a[i][j]*z[j] for j in range(2)) for i in range(2)),p)
        self.assertEqual(a[0][0]*a[1][1]-a[0][1]*a[1][0],math.prod(s))

    def test_iid_batch_variance(self):
        for n in range(1,7):
            samples = [sum(xs)/F(n) for xs in product((F(-1),F(1)),repeat=n)]
            self.assertEqual(sum(samples),0)
            self.assertEqual(sum(s*s for s in samples)/len(samples),F(1,n))

    def test_cauchy_ray_optimal(self):
        for a,b,cap in product(range(6),range(-5,6),range(5)):
            a,b,cap = map(F,(a,b,cap))
            t = min(cap,a/b) if b>0 else cap
            value = lambda x: a*x-b*x*x/2
            self.assertTrue(0<=t<=cap)
            self.assertTrue(all(value(F(i,16)*cap)<=value(t) for i in range(17)))


if __name__ == '__main__':
    unittest.main()

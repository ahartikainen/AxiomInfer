"""Independent exact-rational trust-region identities."""
from fractions import Fraction as Q
import unittest


class TrustRegionContracts(unittest.TestCase):
    def test_positive_curvature(self):
        g,h=Q(-2),Q(2)
        direction=-g
        step=-(g*direction)/(h*direction**2)*direction
        self.assertEqual(step,1)
        self.assertEqual(g+h*step,0)

    def test_negative_curvature(self):
        lo,hi=Q(0),Q(3)
        for _ in range(20):
            m=(lo+hi)/2
            if (2*m)**2<=1:
                lo=m
            else:
                hi=m
        s=2*lo
        self.assertLessEqual(s*s,1)
        self.assertLess(-2*s-s*s/2,0)

    def test_cauchy_and_decrease_budget(self):
        g,L,r=Q(-2),Q(2),Q(1)
        t=min(r/(1+g*g),1/(1+L))
        s=-t*g
        self.assertLessEqual(s*s,r*r)
        improvement=1-(s-1)**2
        self.assertGreaterEqual(improvement,t*g*g/2)
        # An exact geometric accepted-run trajectory for the same quadratic.
        xs=[Q(1)-Q(1,2)**i for i in range(7)]
        F=[(x-1)**2 for x in xs]
        G=[4*(x-1)**2 for x in xs[:-1]]
        rate=Q(3,16)
        self.assertEqual(rate*sum(G),F[0]-F[-1])
        self.assertLessEqual(min(G),(F[0]-0)/(rate*len(G)))

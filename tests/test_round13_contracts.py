"""Exact arithmetic checks for local implicit root and momentum contracts."""
from fractions import Fraction as Q
import unittest


class LocalImplicitContracts(unittest.TestCase):
    def test_affine_root_box(self):
        lo,hi=Q(0),Q(4)
        for _ in range(8):
            lo,hi=1+lo/2,1+hi/2
        self.assertLessEqual(lo,2)
        self.assertLessEqual(2,hi)
        self.assertEqual(hi-lo,Q(4,256))

    def test_affine_implicit_reversal(self):
        # H(q,p)=q*p + (q^2+p^2)/2: force=q+p, velocity=q+p.
        def step(q,p,eps):
            r=(p-eps*q/2)/(1+eps/2)
            x=(q+eps*(q+2*r)/2)/(1-eps/2)
            return x,r-eps*(x+r)/2
        for eps in (Q(1,4),Q(-1,4),Q(1,2)):
            q,p=Q(3,7),Q(-4,5)
            self.assertEqual(step(*step(q,p,eps),-eps),(q,p))

    def test_rotated_factor(self):
        u=[[Q(3,5),Q(-4,5)],[Q(4,5),Q(3,5)]]
        scale=[2,3]
        factor=[[u[i][j]*scale[j] for j in range(2)] for i in range(2)]
        for i in range(2):
            for j in range(2):
                self.assertEqual(sum(factor[i][k]*factor[j][k] for k in range(2)),
                    sum(u[i][k]*scale[k]**2*u[j][k] for k in range(2)))

"""Independent numerical checks of basis-free spectral identities."""
import math
from fractions import Fraction as Q
import unittest


def mul(a, b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def transpose(a):
    return list(map(list,zip(*a)))


def compose(u,s):
    return mul(mul(u,[[s[i] if i==j else 0 for j in range(len(s))] for i in range(len(s))]),transpose(u))


def softabs(x, alpha=2):
    return 1/alpha if x==0 else x/math.tanh(alpha*x)


class SpectralContracts(unittest.TestCase):
    def test_exact_rotation(self):
        u=[[Q(3,5),Q(-4,5)],[Q(4,5),Q(3,5)]]
        self.assertEqual(mul(transpose(u),u),[[1,0],[0,1]])
        self.assertEqual(compose(u,[3,3]),[[3,0],[0,3]])
        self.assertNotEqual(compose(u,[2,-3]),[[2,0],[0,-3]])

    def test_crossing_at_zero(self):
        u=[[0.6,-0.8],[0.8,0.6]]
        for h in (1e-2,1e-3,1e-4):
            g=compose(u,[softabs(h),softabs(-h)])
            for i in range(2):
                for j in range(2):
                    self.assertLess(abs(g[i][j]-(0.5 if i==j else 0)),h*h)

    def test_divided_difference_bound(self):
        xs=[-100,-5,-1,-0.1,0,0.1,1,5,100]
        for x in xs:
            for y in xs:
                self.assertLessEqual(abs(softabs(x)-softabs(y)),abs(x-y)+1e-12)

"""Independent exact-arithmetic cross-checks of the new mathematical contracts."""
from fractions import Fraction as Q
import unittest


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def det(a):
    return a[0][0]*a[1][1] - a[0][1]*a[1][0]


def inv(a):
    d = det(a)
    return [[a[1][1]/d, -a[0][1]/d], [-a[1][0]/d, a[0][0]/d]]


def add(a, b, t):
    return [[x+t*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def neg(a):
    return [[-x for x in r] for r in a]


class MatrixCalculusChecks(unittest.TestCase):
    def setUp(self):
        self.g = [[Q(3), Q(1)], [Q(1), Q(2)]]
        self.d = [[Q(2), Q(-1)], [Q(-1), Q(1)]]

    def test_jacobi(self):
        t = Q(1, 7)
        gd = matmul(inv(self.g), self.d)
        trace = gd[0][0] + gd[1][1]
        # For a 2x2 determinant the centered difference is exact.
        derivative = (det(add(self.g, self.d, t))-det(add(self.g, self.d, -t)))/(2*t)
        self.assertEqual(derivative, det(self.g)*trace)

    def test_inverse_product_derivative(self):
        i = inv(self.g)
        di = neg(matmul(matmul(i, self.d), i))
        self.assertEqual(add(matmul(di, self.g), matmul(i, self.d), 1), [[0, 0], [0, 0]])

    def test_kinetic_direction(self):
        i = inv(self.g)
        p = [[Q(2)], [Q(-3)]]
        v = matmul(i, p)
        dv = matmul(self.d, v)
        di = neg(matmul(matmul(i, self.d), i))
        kinetic = matmul([list(zip(*p))[0]], matmul(di, p))[0][0]/2
        self.assertEqual(kinetic, -sum(a[0]*b[0] for a, b in zip(v, dv))/2)

    def test_kick_momentum_derivative(self):
        i, di = Q(1, 2), Q(3)
        r, eps, h = Q(2), Q(1), Q(1, 17)
        kick = lambda x: eps*di*(i*x)**2/4
        self.assertEqual((kick(r+h)-kick(r-h))/(2*h), eps*di*i*i*r/2)
        self.assertEqual(eps*di*i*i*r/2, Q(3, 4))


class RescueChecks(unittest.TestCase):
    def test_small_gradient_and_zero_coordinate(self):
        g = [Q(1, 10**12), Q(0)]
        w = g.copy()
        norm = sum(x*x for x in w)
        dot = sum(x*y for x, y in zip(g,w))
        self.assertGreater(norm, 0)
        self.assertGreaterEqual(dot, 3*norm/4)
        self.assertLessEqual(norm, 4*norm)
        eta = Q(1,2)
        new = [x-eta*y for x, y in zip(g,w)]
        self.assertGreaterEqual((norm-sum(x*x for x in new))/2, eta*norm/16)

    def test_uncertain_gradient_and_invalid_step(self):
        lo, hi = Q(-1), Q(1)
        midpoint = (lo+hi)/2
        self.assertEqual(midpoint*midpoint, 0)  # Cannot certify strict descent.
        self.assertGreater(Q(1)*Q(2), 1)  # Invalid smoothness/step product.

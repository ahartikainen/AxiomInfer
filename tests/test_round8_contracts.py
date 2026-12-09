"""Independent exact-arithmetic checks for the stopped dyadic kernel.
These are regression checks, not a proof of the Lean implementation.
"""
from fractions import Fraction as F
from itertools import product
import math
import unittest


def admissible(tests, d, k):
    return d == 0 or (tests[d, k] and admissible(tests, d-1, 2*k)
                      and admissible(tests, d-1, 2*k+1))


def grow(tests, i, depth):
    for d in range(1, depth+1):
        if not admissible(tests, d, i >> d):
            return d-1
    return depth


def block(tests, i, depth):
    d = grow(tests, i, depth)
    return tuple(range((i >> d) << d, ((i >> d)+1) << d))


def transition(weights, depth, tests_for_anchor):
    # Periodic exact finite analogue of a volume-preserving orbit. Rank
    # multiplicities are intentional, including windows longer than orbit.
    size, n = len(weights), 2**depth
    kernel = [[F(0) for _ in weights] for _ in weights]
    for x in range(size):
        for i in range(n):
            anchor = (x-i) % size
            ranks = block(tests_for_anchor(anchor), i, depth)
            total = sum(weights[(anchor+j) % size] for j in ranks)
            for j in ranks:
                y = (anchor+j) % size
                kernel[x][y] += F(weights[y], n*total)
    return kernel


class Round8Contracts(unittest.TestCase):
    def test_all_depth_three_tables(self):
        depth = 3
        nodes = [(d, k) for d in range(1, depth+1) for k in range(2**(depth-d))]
        for values in product([False, True], repeat=len(nodes)):
            tests = dict(zip(nodes, values))
            for i in range(2**depth):
                b = block(tests, i, depth)
                self.assertIn(i, b)
                self.assertEqual(grow(tests, i, depth), max(d for d in range(depth+1) if admissible(tests,d,i>>d)))
                for j in b:
                    self.assertEqual(block(tests,j,depth), b)

    def test_dynamic_cycle_balance_and_multiplicity(self):
        for weights in ([1, 2, 5], [2, 3, 7, 11, 13], [1]):
            for depth in range(4):
                def tests(anchor):
                    return {(d,k): (anchor+3*d+k) % 4 != 0
                            for d in range(1,depth+1) for k in range(2**(depth-d))}
                K = transition(weights, depth, tests)
                for x, row in enumerate(K):
                    self.assertEqual(sum(row), 1)
                    for y, value in enumerate(row):
                        self.assertEqual(weights[x]*value, weights[y]*K[y][x])

    def test_invalid_child_cannot_be_hidden(self):
        t = {(1,0):True, (1,1):False, (2,0):True}
        self.assertEqual(block(t,0,2), (0,1))
        self.assertEqual(block(t,2,2), (2,))

    def test_scalar_generalized_tangent_determinant(self):
        # Different Hessian blocks at both endpoints; scalar mixed
        # blocks equal their adjoints. Solve the tangent equations exactly.
        h = F(1,10)
        for A, B, C, A2, B2, C2 in product([-2, 0, 3], repeat=6):
            def tangent(q,p):
                r = (p-h*A*q)/(1+h*B)
                Q = (q+h*(B*q+(C+C2)*r))/(1-h*B2)
                P = r-h*(A2*Q+B2*r)
                return Q,P
            a,c = tangent(F(1),F(0))
            b,d = tangent(F(0),F(1))
            self.assertEqual(a*d-b*c, 1)

    def test_softabs_derivative_nonzero(self):
        for alpha in (0.25, 1.0, 3.0):
            for x in (-2., -.5, .5, 2.):
                e = math.exp(2*alpha*x)
                slope = (e+1)/(e-1)-4*alpha*x*e/(e-1)**2
                def f(v):
                    return v/math.tanh(alpha*v)
                h=1e-5
                self.assertAlmostEqual(slope,(f(x+h)-f(x-h))/(2*h), places=7)


if __name__ == '__main__':
    unittest.main()

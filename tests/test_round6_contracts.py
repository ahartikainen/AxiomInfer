"""Independent exact-arithmetic sanity checks for Round 6 contracts."""
from fractions import Fraction as F
import itertools
import math
import unittest


class Round6Contracts(unittest.TestCase):
    def test_sqrt_brackets(self):
        for x in (F(0), F(1, 100), F(2), F(4), F(100)):
            lo, hi = F(0), max(F(1), x)
            for _ in range(20):
                mid = (lo + hi) / 2
                if mid * mid <= x:
                    lo = mid
                else:
                    hi = mid
                self.assertLessEqual(lo * lo, x)
                self.assertGreaterEqual(hi * hi, x)
            self.assertEqual(hi - lo, max(F(1), x) / 2**20)

    def test_log_initial_brackets(self):
        for i in range(1, 65):
            x = F(i, 16)
            lo, hi = 1 - 1/x, x - 1
            self.assertLessEqual(float(lo), math.log(float(x)))
            self.assertGreaterEqual(float(hi), math.log(float(x)))

    def test_nearest_finite_toy_format(self):
        exponents = range(-3, 3)
        mantissas = range(-7, 8)
        values = {m * F(2)**e for m, e in itertools.product(mantissas, exponents)}
        for i in range(-100, 101):
            x = F(i, 7)
            candidates = [max(-7, min(7, round(x / F(2)**e))) * F(2)**e for e in exponents]
            self.assertEqual(min(abs(x-v) for v in candidates), min(abs(x-v) for v in values))

    def test_particle_rank_law(self):
        weights = [1, 3, 2]
        pop = [0, 1, 0]
        mutation = [[3, 1], [1, 3]]
        ancestors = [i for i, w in enumerate(weights) for _ in range(w)]
        def choose(row, rank):
            return [j for j, w in enumerate(row) for _ in range(w)][rank]
        for y in range(2):
            count = sum(choose(mutation[pop[j]], s) == y for j in ancestors for s in range(4))
            expected = sum(weights[j]*mutation[pop[j]][y] for j in range(3))
            self.assertEqual(count, expected)
            self.assertEqual(F(sum(weights), 3)*F(count, sum(weights)*4), F(expected, 12))

    def test_tree_order(self):
        def tree(depth, x):
            if depth == 0:
                return [x]
            left = tree(depth-1, x)
            return left + tree(depth-1, left[-1]+1)
        for depth in range(9):
            self.assertEqual(tree(depth, 5), list(range(5, 5+2**depth)))

    def test_quadratic_leapfrog(self):
        q, p, eps = F(1), F(0), F(1)
        r = p - eps*q/2
        q_new = q + eps*r
        p_new = -(r - eps*q_new/2)
        self.assertEqual((q_new, p_new), (F(1, 2), F(3, 4)))
        self.assertLess((q_new*q_new+p_new*p_new)/2, (q*q+p*p)/2)

    def test_generalized_inverse(self):
        # H = (q^2 + p^2)/2 + q*p, unique roots for |eps| < 2.
        def step(q, p, eps):
            r = (p-eps*q/2)/(1+eps/2)
            x = (q+eps*(q+2*r)/2)/(1-eps/2)
            return x, r-eps*(x+r)/2
        for q, p, eps in itertools.product(map(F, range(-2, 3)), map(F, range(-2, 3)), (F(1, 4), F(-1, 3))):
            self.assertEqual(step(*step(q, p, eps), -eps), (q, p))

    def test_curvature_and_armijo(self):
        x, g, direction = F(1), F(2), F(-2)
        slope = g*direction
        accepted = next(t for t in (F(1), F(1, 2), F(1, 4)) if (x+t*direction)**2 <= x*x+t*slope/2)
        y = x+accepted*direction
        self.assertEqual(y, 0)
        self.assertGreater((y-x)*(2*y-g), 0)

    def test_pathwise_derivative(self):
        mu, a, noise = 0.3, -0.5, 1.7
        def f(log_scale):
            theta = mu + math.exp(log_scale)*noise
            return -theta*theta/2 + log_scale
        analytic = -(mu + math.exp(a)*noise)*math.exp(a)*noise + 1
        self.assertAlmostEqual((f(a+1e-5)-f(a-1e-5))/2e-5, analytic, places=8)

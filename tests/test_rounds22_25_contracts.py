"""Independent exact arithmetic checks for the new reference contracts.

These are model/formula tests, not evidence of Lean source correspondence.
"""
from fractions import Fraction as Q
from itertools import product
import unittest


def det(a):
    n = len(a)
    if n == 0:
        return Q(1)
    return sum((-1)**j * a[0][j] * det([row[:j] + row[j+1:] for row in a[1:]])
               for j in range(n))


def adj(a):
    n = len(a)
    return [[det([row if k != j else [Q(l == i) for l in range(n)]
                  for k, row in enumerate(a)]) for j in range(n)] for i in range(n)]


class IntegratedContracts(unittest.TestCase):
    def test_det_adjugate_exact(self):
        for a, b, c in product(range(-3, 4), repeat=3):
            mat = [[Q(a), Q(b)], [Q(b), Q(c)]]
            d = det(mat)
            self.assertEqual(d, a*c-b*b)
            ad = adj(mat)
            self.assertEqual([[sum(mat[i][k]*ad[k][j] for k in range(2)) for j in range(2)]
                              for i in range(2)], [[d, 0], [0, d]])

    def test_nondiagonal_inverse(self):
        a = [[Q(3), Q(1)], [Q(1), Q(2)]]
        d = det(a)
        self.assertEqual(d, 5)
        inv = [[v/d for v in row] for row in adj(a)]
        self.assertEqual(inv, [[Q(2, 5), Q(-1, 5)], [Q(-1, 5), Q(3, 5)]])

    def test_rescue_descent_and_radius_floor(self):
        x, eta, rate, floor, cap, radius = Q(4), Q(1, 2), Q(1, 32), Q(1, 8), Q(4), Q(1)
        for _ in range(12):
            y = x-eta*x
            self.assertGreaterEqual((x*x-y*y)/2, rate*x*x)
            radius = min(cap, max(floor, radius/2))
            self.assertGreaterEqual(radius, floor)
            x = y
        self.assertEqual(radius, floor)

    def test_all_or_nothing_batch_success(self):
        # A discrete mock trial law for testing the product/conditioning
        # identity without approximating the true Gaussian probability.
        trial_success, budget, dim, batch = Q(3, 4), 3, 2, 3
        a = (1-(1-trial_success)**budget)**(dim*batch)
        single_mass = sum((1-trial_success)**i * trial_success for i in range(budget))
        self.assertEqual(a, single_mass**(dim*batch))
        self.assertGreater(a, 0)
        self.assertLess(a, 1)

    def test_continuous_mixture_moments(self):
        # Independent mutation laws Uniform[a,b]; compare exact first
        # and second moments of the mixture without discretizing support.
        weights = [Q(2, 3), Q(7, 5), Q(0)]
        supports = [(Q(-1), Q(3)), (Q(2), Q(4)), (Q(-9), Q(-8))]
        total = sum(weights)
        for moments in ([ (a+b)/2 for a,b in supports ],
                        [ (a*a+a*b+b*b)/3 for a,b in supports ]):
            expected = sum(w/total*m for w,m in zip(weights,moments))
            self.assertEqual(total/len(weights)*expected,
                             sum(w*m for w,m in zip(weights,moments))/len(weights))

    def test_extinct_mixture_zero_contribution(self):
        for mean in (Q(0), Q(13, 7), Q(10**10)):
            self.assertEqual(Q(0)*mean, 0)


if __name__ == '__main__':
    unittest.main()

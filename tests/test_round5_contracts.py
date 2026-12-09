"""Independent checks of the round-5 formulas; not substitutes for Lean."""
from fractions import Fraction as F
from itertools import product
import unittest


def rank(cap, bound, word):
    if bound > 0 and word < cap // bound * bound:
        return word % bound
    return None


def select(weights, r):
    for i, w in enumerate(weights):
        if r < w:
            return i
        r -= w
    return None


def mh(w, proposal, x, r, a):
    y = select(proposal[x], r)
    if y is None:
        return None
    forward = w[x] * proposal[x][y]
    backward = w[y] * proposal[y][x]
    if a >= max(1, forward):
        return None
    return y if a < min(forward, backward) else x


class Round5Contracts(unittest.TestCase):
    def test_bounded_uniform_preimage(self):
        for cap in range(1, 65):
            for b in range(1, 70):
                counts = [0] * b
                for word in range(cap):
                    r = rank(cap, b, word)
                    if r is not None:
                        counts[r] += 1
                self.assertEqual(counts, [cap // b] * b)

    def test_resampling_counts(self):
        for weights in product(range(4), repeat=3):
            if not sum(weights):
                continue
            for cap in (8, 16, 29):
                out = [select(weights, r) for w in range(cap)
                       if (r := rank(cap, sum(weights), w)) is not None]
                for i, weight in enumerate(weights):
                    self.assertEqual(out.count(i), weight * (cap // sum(weights)))

    def test_integer_mh_complete_row_balance(self):
        for w in product(range(4), repeat=2):
            for a, b in product(range(5), repeat=2):
                q = ((a, 4-a), (b, 4-b))
                matrix = [[F(0) for _ in range(2)] for _ in range(2)]
                for x in range(2):
                    for r in range(4):
                        y = select(q[x], r)
                        n = max(1, w[x] * q[x][y])
                        for s in range(n):
                            z = mh(w, q, x, r, s)
                            matrix[x][z] += F(1, 4*n)
                    self.assertEqual(sum(matrix[x]), 1)
                self.assertEqual(w[0]*matrix[0][1], w[1]*matrix[1][0])

    def test_local_nearest_even(self):
        for num in range(-100, 101):
            for den in range(1, 20):
                x = F(num, den)
                k = x.numerator // x.denominator
                f = x-k
                result = k if f < F(1,2) or (f == F(1,2) and k % 2 == 0) else k+1
                self.assertEqual(result, round(x))
                self.assertLessEqual(abs(result-x), F(1,2))
                if f == F(1,2):
                    self.assertEqual(result % 2, 0)

    def test_rational_interval_corner_products(self):
        for a,b,c,d in product(range(-3,4), repeat=4):
            if a>b or c>d:
                continue
            lo,hi = min(a*c,a*d,b*c,b*d),max(a*c,a*d,b*c,b*d)
            for x in (F(a),F(a+b,2),F(b)):
                for y in (F(c),F(c+d,2),F(d)):
                    self.assertLessEqual(lo,x*y)
                    self.assertLessEqual(x*y,hi)

    def test_lbfgs_scalar_curvature(self):
        for s in range(-4,5):
            for y in range(-4,5):
                if s*y <= 0:
                    continue
                for q in range(-4,5):
                    rho = F(1,s*y)
                    alpha = rho*s*q
                    r = F(3,2)*(q-alpha*y)
                    beta = rho*y*r
                    out = r+(alpha-beta)*s
                    self.assertEqual(out,F(s,y)*q)
                    self.assertGreaterEqual(out*q,0)


if __name__ == '__main__':
    unittest.main()

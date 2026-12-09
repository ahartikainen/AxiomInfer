"""Independent exact-rational regression checks; Lean audit is separate."""
from fractions import Fraction as F
from itertools import product
import random
import unittest

MIN = -(1 << 63)
MAX = (1 << 63) - 1


def guarded_sub(a, b):
    if b > 0:
        if a < MIN + b:
            return None
    elif a > MAX + b:
        return None
    return a - b


def round_out(p, x):
    x = x * (1 << p)
    return x.numerator // x.denominator, -((-x.numerator) // x.denominator)


def decision(u, a, b):
    lo, hi = min(0, a[0] - b[1]), min(0, a[1] - b[0])
    return 'accept' if u[1] <= lo else 'reject' if hi < u[0] else 'ambiguous'


def rank_select(weights, r):
    for i, w in enumerate(weights):
        if r < w:
            return i
        r -= w
    return None


class NumericalContracts(unittest.TestCase):
    def test_signed_word_guard(self):
        rng = random.Random(20261209)
        edges = [MIN, MIN + 1, MIN + 2, -2, -1, 0, 1, 2, MAX - 2, MAX - 1, MAX]
        for a, b in list(product(edges, repeat=2)) + [(rng.randint(MIN, MAX), rng.randint(MIN, MAX)) for _ in range(10000)]:
            v = a - b
            self.assertEqual(guarded_sub(a, b), v if MIN <= v <= MAX else None)

    def test_dyadic_decisions(self):
        rng = random.Random(42)
        for _ in range(4000):
            p = rng.randrange(1, 115)
            u = F(-rng.randrange(100), rng.randrange(1, 100))
            a = F(rng.randrange(-100, 100), rng.randrange(1, 100))
            b = F(rng.randrange(-100, 100), rng.randrange(1, 100))
            for x in (u, a, b):
                lo, hi = round_out(p, x)
                self.assertLessEqual(F(lo, 1 << p), x)
                self.assertLessEqual(x, F(hi, 1 << p))
                self.assertLess(x - F(lo, 1 << p), F(1, 1 << p))
                self.assertLess(F(hi, 1 << p) - x, F(1, 1 << p))
            d = decision(round_out(p, u), round_out(p, a), round_out(p, b))
            if d == 'accept':
                self.assertLessEqual(u, min(0, a - b))
            elif d == 'reject':
                self.assertGreater(u, min(0, a - b))

    def test_categorical_rank_counts(self):
        for n in range(6):
            for weights in product(range(4), repeat=n):
                total = sum(weights)
                ranks = [rank_select(weights, r) for r in range(total)]
                self.assertEqual([ranks.count(i) for i in range(n)], list(weights))
                self.assertIsNone(rank_select(weights, total))


if __name__ == '__main__':
    unittest.main()

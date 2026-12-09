"""Independent checks of the local-branch guard and exact round trips."""
from fractions import Fraction as Q
import unittest


def guarded(proposal, admitted, x):
    if x not in admitted:
        return x
    y = proposal[x]
    return y if y in admitted and proposal[y] == x else x


def step(z, h):
    q, p = z
    r = p - h*q/2
    x = q + h*r
    return x, r - h*x/2


def flip(z):
    return z[0], -z[1]


class GuardedReferenceTests(unittest.TestCase):
    def test_partial_roundtrip_guard_is_permutation(self):
        p = {0: 1, 1: 0, 2: 3, 3: 4, 4: 2, 5: 5}
        for mask in range(1 << len(p)):
            a = {x for x in p if mask & (1 << x)}
            t = {x: guarded(p, a, x) for x in p}
            self.assertEqual(set(t.values()), set(p))
            self.assertTrue(all(t[t[x]] == x for x in p))

    def test_guarded_mh_balance_nonuniform_weights(self):
        p = {0: 1, 1: 0, 2: 3, 3: 2}
        w = [Q(1, 7), Q(2, 7), Q(3, 7), Q(1, 7)]
        a = {0, 1, 2}
        k = [[Q(0) for _ in p] for _ in p]
        for x in p:
            y = guarded(p, a, x)
            acc = min(Q(1), w[y] / w[x])
            k[x][y] += acc
            k[x][x] += 1-acc
        self.assertTrue(all(sum(row) == 1 for row in k))
        for x in p:
            for y in p:
                self.assertEqual(w[x]*k[x][y], w[y]*k[y][x])

    def test_exact_reverse_roots(self):
        for q in map(Q, range(-3, 4)):
            for p in map(Q, range(-3, 4)):
                for h in [Q(1, 16), Q(1, 2), Q(1), Q(3, 2)]:
                    z = q, p
                    self.assertEqual(step(flip(step(z, h)), h), flip(z))

    def test_repeated_exact_reverse(self):
        z = (Q(1, 2), Q(1, 2))
        for n in range(10):
            y = z
            for _ in range(n):
                y = step(y, Q(1, 2))
            y = flip(y)
            for _ in range(n):
                y = step(y, Q(1, 2))
            self.assertEqual(flip(y), z)


if __name__ == '__main__':
    unittest.main()

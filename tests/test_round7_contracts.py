"""Independent exact-arithmetic checks for the round-7 specifications."""
from fractions import Fraction as F
from itertools import product
import unittest


def advance(mass, potential, kernel):
    return [sum(mass[x] * potential[x] * kernel[x][y] for x in range(len(mass))) for y in range(len(mass))]


def particle_distribution(pop, potential, mutation):
    weights = [potential[x] for x in pop]
    total = sum(weights)
    marginal = [sum(F(w, total) * mutation[x][y] for x, w in zip(pop, weights)) for y in range(len(mutation))]
    for out in product(range(len(mutation)), repeat=len(pop)):
        prob = F(1)
        for y in out:
            prob *= marginal[y]
        yield out, prob, F(total, len(pop))


class TestRound7(unittest.TestCase):
    def test_exact_rational_mh_balance(self):
        for wa, wb, qa, qb in product((F(0), F(1, 3), F(2, 5), F(1)), repeat=4):
            if wa == wb == 0:
                continue
            a, b = wa * qa, wb * qb
            ab = qa * min(F(1), b / a) if a else F(0)
            ba = qb * min(F(1), a / b) if b else F(0)
            self.assertEqual(wa * ab, wb * ba)

    def test_joint_rank_count(self):
        # Two particles with weights 1 and 3; identity mutation with 2 ranks.
        valid = list(product(range(4), range(2)))
        counts = {}
        for r0, r1 in product(valid, repeat=2):
            out = (int(r0[0] >= 1), int(r1[0] >= 1))
            counts[out] = counts.get(out, 0) + 1
        self.assertEqual(counts, {(0, 0): 4, (0, 1): 12, (1, 0): 12, (1, 1): 36})

    def test_multistage_smc_evidence(self):
        initial = [F(1, 3), F(2, 3)]
        stages = [([1, 3], [[F(3, 4), F(1, 4)], [F(1, 2), F(1, 2)]]),
                  ([2, 5], [[F(1, 2), F(1, 2)], [F(1, 4), F(3, 4)]]),
                  ([4, 1], [[F(1), F(0)], [F(0), F(1)]])]
        for n in (1, 2, 3):
            law = {p: initial[p[0]] for p in product(range(2), repeat=n)}
            for p in law:
                for x in p[1:]:
                    law[p] *= initial[x]
            exact = initial[:]
            for potential, kernel in stages:
                new = {}
                for pop, mass in law.items():
                    for out, prob, z in particle_distribution(pop, potential, kernel):
                        new[out] = new.get(out, F(0)) + mass * z * prob
                law = new
                exact = advance(exact, potential, kernel)
                self.assertEqual(sum(law.values()), sum(exact))
                for y in range(2):
                    self.assertEqual(sum(m * F(p.count(y), n) for p, m in law.items()), exact[y])

    def test_reroot_balance(self):
        w = [F(1), F(3), F(2)]
        trees = [{0, 1}, {1, 2}, {0}, {2}]
        root = [[F(1, 2), 0, F(1, 2), 0], [F(1, 2), F(1, 2), 0, 0], [0, F(1, 2), 0, F(1, 2)]]
        def k(x, y):
            return sum(root[x][t] * w[y] / sum(w[z] for z in tree) for t, tree in enumerate(trees) if y in tree)
        for x, y in product(range(3), repeat=2):
            self.assertEqual(w[x] * k(x, y), w[y] * k(y, x))
        for x in range(3):
            self.assertEqual(sum(k(x, y) for y in range(3)), 1)

    def test_diagonal_convergence(self):
        for a, rate, center, x in product((F(1, 2), F(1), F(2)), (F(1, 4), F(1, 2)), (F(-2), F(1)), (F(-3), F(5))):
            rho = abs(1 - rate * a)
            v = x
            for k in range(10):
                self.assertEqual(v-center, (1-rate*a)**k*(x-center))
                self.assertEqual(a*(v-center)**2/2, rho**(2*k)*a*(x-center)**2/2)
                v -= rate*a*(v-center)

    def test_checked_subtraction_boundaries(self):
        lo, hi = -(2**63), 2**63-1
        for a, b in product((lo, lo+1, -2, -1, 0, 1, 2, hi-1, hi), repeat=2):
            guard = lo+b <= a if b > 0 else a <= hi+b
            self.assertEqual(guard, lo <= a-b <= hi)


if __name__ == '__main__':
    unittest.main()

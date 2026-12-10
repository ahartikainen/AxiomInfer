"""Independent exact two-state checks of the SMC moment bound, not Lean proofs."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb
import unittest


def count_law(n, p):
    return [Q(comb(n, k)) * p**k * (1-p)**(n-k) for k in range(n+1)]


def particle_law(n, p, stages):
    # Compress an exchangeable two-state population to its count of ones.
    law = {(k, Q(1)): mass for k, mass in enumerate(count_law(n, p)) if mass}
    for (w0, w1), (q0, q1) in stages:
        out = defaultdict(Q)
        for (k, z), prob in law.items():
            total = (n-k)*w0+k*w1
            offspring_p = ((n-k)*w0*q0+k*w1*q1)/total if total else Q(1, 3)
            for j, mass in enumerate(count_law(n, offspring_p)):
                if mass:
                    out[j, z*total/n] += prob*mass
        law = out
    return law


def exact_fk(p, stages, f):
    a, b = 1-p, p
    for (w0, w1), (q0, q1) in stages:
        a, b = a*w0*(1-q0)+b*w1*(1-q1), a*w0*q0+b*w1*q1
    return a*f[0]+b*f[1]


class MultistageVarianceTests(unittest.TestCase):
    def check_bound(self, n, p, stages, f):
        law = particle_law(n, p, stages)
        self.assertEqual(sum(law.values()), 1)
        target = exact_fk(p, stages, f)
        values = [(z*((n-k)*f[0]+k*f[1])/n, prob) for (k, z), prob in law.items()]
        mean = sum(v*prob for v, prob in values)
        self.assertEqual(mean, target)
        var = sum((v-target)**2*prob for v, prob in values)
        bound_potential = max((max(w) for w, _ in stages), default=Q(1))
        bound = Q(len(stages)+1, n)*(bound_potential**len(stages)*max(f))**2
        self.assertLessEqual(var, bound)
        for delta in (Q(1, 4), Q(1, 2), Q(1)):
            self.assertLessEqual(sum(prob for v, prob in values if abs(v-target) >= delta), bound/delta**2)
        return law

    def test_multistage_nonconstant_weights(self):
        stages = [((Q(2), Q(3)), (Q(1, 2), Q(3, 4))),
                  ((Q(1, 5), Q(4)), (Q(1, 3), Q(2, 3))),
                  ((Q(3, 5), Q(1, 7)), (Q(3, 4), Q(1, 4)))]
        for n in (1, 2, 4, 8):
            for f in ((Q(1), Q(1)), (Q(0), Q(2)), (Q(3, 4), Q(1, 2))):
                self.check_bound(n, Q(2, 3), stages, f)

    def test_absorbing_extinction(self):
        stages = [((Q(0), Q(1)), (Q(0), Q(1))),
                  ((Q(0), Q(0)), (Q(1, 4), Q(3, 4))),
                  ((Q(3), Q(2)), (Q(1), Q(0)))]
        law = self.check_bound(4, Q(1, 3), stages, (Q(1), Q(1)))
        self.assertTrue(all(z == 0 for _, z in law))

    def test_no_stages(self):
        self.check_bound(5, Q(1, 3), [], (Q(0), Q(2)))

    def test_potentials_below_one(self):
        stages = [((Q(1, 4), Q(1, 2)), (Q(1, 3), Q(2, 3))),
                  ((Q(0), Q(1, 3)), (Q(0), Q(1)))]
        self.check_bound(6, Q(2, 3), stages, (Q(1), Q(2)))


if __name__ == '__main__':
    unittest.main()

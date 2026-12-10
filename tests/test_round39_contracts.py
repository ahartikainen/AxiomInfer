"""Exact-rational SMC ratio and adaptive scheduling regression checks."""
from collections import defaultdict
from fractions import Fraction as Q
import unittest

from test_round38_contracts import count_law, exact_fk, particle_law


def normalized_bad_probability(law, n, f, a, z, delta):
    if z <= 0:
        raise ValueError('normalized target requires positive evidence')
    return sum(prob for (k, evidence), prob in law.items()
               if evidence == 0 or abs(((n-k)*f[0]+k*f[1])/n-a/z) >= delta)


def adaptive_particle_law(n, p, decisions):
    law = {(k, Q(1)): mass for k, mass in enumerate(count_law(n, p)) if mass}
    for select in decisions:
        out = defaultdict(Q)
        for (k, z), prob in law.items():
            stage = select(k, z)
            if stage is None:  # genuine identity: no resampling or evidence update
                out[k, z] += prob
                continue
            (w0, w1), (q0, q1) = stage
            total = (n-k)*w0+k*w1
            offspring_p = ((n-k)*w0*q0+k*w1*q1)/total if total else Q(1, 3)
            for j, mass in enumerate(count_law(n, offspring_p)):
                if mass:
                    out[j, z*total/n] += prob*mass
        law = out
    return law


def expectation(law, n, f):
    return sum(z*((n-k)*f[0]+k*f[1])/n*prob for (k,z),prob in law.items())


class NormalizedAndAdaptiveSMCTests(unittest.TestCase):
    def test_ratio_bound_with_extinction(self):
        stages = [((Q(0), Q(3)), (Q(0), Q(1))),
                  ((Q(1), Q(2)), (Q(1, 3), Q(2, 3)))]
        f = (Q(0), Q(2))
        p = Q(1, 3)
        a, z = exact_fk(p, stages, f), exact_fk(p, stages, (Q(1), Q(1)))
        M = max(max(w) for w, _ in stages)
        for n in (1, 3, 10):
            law = particle_law(n, p, stages)
            extinction = sum(prob for (_,e),prob in law.items() if not e)
            self.assertGreater(extinction, 0)
            for delta in (Q(1, 5), Q(1), Q(3)):
                t = min(z/2, delta*z/(2*(1+abs(a/z))))
                bad = normalized_bad_probability(law, n, f, a, z, delta)
                union = sum(prob for (k,e),prob in law.items()
                            if abs(e*((n-k)*f[0]+k*f[1])/n-a) >= t or abs(e-z) >= t)
                self.assertGreaterEqual(bad, extinction)
                self.assertLessEqual(bad, union)
                self.assertLessEqual(bad, Q(len(stages)+1,n)*M**(2*len(stages))*(max(f)**2+1)/t**2)

    def test_zero_evidence_target_is_undefined(self):
        with self.assertRaises(ValueError):
            normalized_bad_probability({(0,Q(0)): Q(1)}, 1, (Q(0),Q(1)), Q(0), Q(0), Q(1))

    def test_predictable_skip_preserves_compatible_future_test(self):
        identity_resample = ((Q(1), Q(1)), (Q(0), Q(1)))
        weight_mutate = ((Q(1, 2), Q(3, 2)), (Q(1, 3), Q(2, 3)))
        n, p = 4, Q(1, 3)
        stages = [identity_resample, weight_mutate, identity_resample]
        decisions = [lambda k,z: None if k % 2 == 0 else identity_resample,
                     lambda k,z: weight_mutate,
                     lambda k,z: None if z > 1 else identity_resample]
        law = adaptive_particle_law(n,p,decisions)
        self.assertEqual(sum(law.values()), 1)
        self.assertNotEqual(law, particle_law(n,p,stages))
        M = max(Q(1), *(max(w) for w, _ in stages))
        z = exact_fk(p, stages, (Q(1), Q(1)))
        for f in ((Q(1),Q(1)),(Q(0),Q(1)),(Q(2),Q(1,3))):
            a = exact_fk(p,stages,f)
            self.assertEqual(expectation(law,n,f), a)
            variance = sum(prob*(e*((n-k)*f[0]+k*f[1])/n-a)**2
                           for (k,e),prob in law.items())
            self.assertLessEqual(variance, Q(len(stages)+1,n)*(M**len(stages)*max(f))**2)
            for delta in (Q(1,4), Q(1,2), Q(1)):
                t = min(z/2, delta*z/(2*(1+abs(a/z))))
                self.assertLessEqual(normalized_bad_probability(law,n,f,a,z,delta),
                                     Q(len(stages)+1,n)*M**(2*len(stages))*(max(f)**2+1)/t**2)

    def test_naive_adaptation_can_bias_common_target(self):
        # Both fixed choices have the same terminal distribution AND evidence:
        # weights are opposite, and the mutation resets to the same fair coin.
        reset = (Q(1,2),Q(1,2))
        a = ((Q(3,2),Q(1,2)),reset)
        b = ((Q(1,2),Q(3,2)),reset)
        p = Q(1,2)
        for f in ((Q(1),Q(1)),(Q(0),Q(1))):
            self.assertEqual(exact_fk(p,[a],f), exact_fk(p,[b],f))
        law = adaptive_particle_law(1,p,[lambda k,z: a if k == 0 else b])
        self.assertEqual(expectation(law,1,(Q(1),Q(1))), Q(3,2))
        self.assertEqual(exact_fk(p,[a],(Q(1),Q(1))), Q(1))
        self.assertEqual(expectation(law,1,(Q(0),Q(1))), Q(3,4))


if __name__ == '__main__':
    unittest.main()

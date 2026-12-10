"""Independent exact-rational checks of the bootstrap filtering convention."""
from fractions import Fraction as Q
import unittest

from test_round38_contracts import particle_law


def forward_filter(p, likelihoods, transitions):
    if len(likelihoods) != len(transitions)+1:
        raise ValueError('each transition must connect consecutive observations')
    a, b = 1-p, p
    for i, (g0, g1) in enumerate(likelihoods):
        a, b = a*g0, b*g1
        if i < len(transitions):
            q0, q1 = transitions[i]
            a, b = a*(1-q0)+b*(1-q1), a*q0+b*q1
    return a, b


def bootstrap_stages(likelihoods, transitions):
    if len(likelihoods) != len(transitions)+1:
        raise ValueError('incompatible observation and transition counts')
    return list(zip(likelihoods, list(transitions)+[(Q(0), Q(1))]))


class BootstrapFilterTests(unittest.TestCase):
    def setUp(self):
        self.p = Q(1, 3)
        self.gs = [(Q(3, 4), Q(1, 4)), (Q(1, 4), Q(3, 4))]
        self.ks = [(Q(1, 5), Q(4, 5))]

    def test_exact_forward_filter_and_evidence_increment(self):
        first = forward_filter(self.p, self.gs[:1], [])
        final = forward_filter(self.p, self.gs, self.ks)
        self.assertEqual(first, (Q(1, 2), Q(1, 12)))
        self.assertEqual(final, (Q(5, 48), Q(1, 8)))
        self.assertEqual(sum(final), Q(11, 48))
        self.assertEqual(final[1]/sum(final), Q(6, 11))
        filtered_p = first[1]/sum(first)
        q0, q1 = self.ks[0]
        predictive_p = (1-filtered_p)*q0+filtered_p*q1
        incremental = (1-predictive_p)*self.gs[1][0]+predictive_p*self.gs[1][1]
        self.assertEqual(incremental, Q(11, 28))
        self.assertEqual(sum(first)*incremental, sum(final))

    def test_terminal_filter_targets_current_not_next_state(self):
        stages = bootstrap_stages(self.gs[:1], [])
        self.assertEqual(stages[-1][1], (Q(0), Q(1)))
        law = particle_law(3, self.p, stages)
        self.assertEqual(sum(z*prob for (_, z), prob in law.items()), Q(7, 12))
        self.assertEqual(sum(z*k/3*prob for (k, z), prob in law.items()), Q(1, 12))
        # Propagation after the final observation would change the target.
        wrong = particle_law(3, self.p, [(self.gs[0], self.ks[0])])
        self.assertEqual(sum(z*k/3*prob for (k, z), prob in wrong.items()), Q(1, 6))

    def test_particle_filter_unnormalized_moments(self):
        target = forward_filter(self.p, self.gs, self.ks)
        stages = bootstrap_stages(self.gs, self.ks)
        for n in (1, 2, 4, 8):
            law = particle_law(n, self.p, stages)
            self.assertEqual(sum(law.values()), 1)
            for f in ((Q(1), Q(1)), (Q(0), Q(1)), (Q(2), Q(1, 3))):
                mean = target[0]*f[0]+target[1]*f[1]
                vals = [(z*((n-k)*f[0]+k*f[1])/n, prob) for (k, z), prob in law.items()]
                self.assertEqual(sum(v*prob for v, prob in vals), mean)
                bound = Q(len(stages)+1, n)*(Q(3, 4)**len(stages)*max(f))**2
                self.assertLessEqual(sum(prob*(v-mean)**2 for v, prob in vals), bound)

    def test_extinction_at_last_observation(self):
        gs = self.gs[:1]+[(Q(0), Q(0))]
        self.assertEqual(forward_filter(self.p, gs, self.ks), (0, 0))
        law = particle_law(3, self.p, bootstrap_stages(gs, self.ks))
        self.assertEqual(sum(prob for (_, z), prob in law.items() if z == 0), 1)

    def test_reject_incomplete_observation_schedule(self):
        with self.assertRaises(ValueError):
            forward_filter(self.p, self.gs, [])
        with self.assertRaises(ValueError):
            bootstrap_stages([], [])


if __name__ == '__main__':
    unittest.main()

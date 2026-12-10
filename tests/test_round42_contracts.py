"""Independent exact-rational checks of grid annealing and pilot independence."""
from fractions import Fraction as Q
import unittest

from test_round38_contracts import particle_law


def select_jump(weights, grid, threshold):
    if not weights or sum(weights) <= 0 or any(w < 0 for w in weights):
        return None
    for d in range(grid, 0, -1):
        wd = [w**d for w in weights]
        if sum(wd)**2 >= threshold*sum(w*w for w in wd):
            return d
    return None


def partition(grid, d):
    if not 0 < d <= grid:
        raise ValueError('invalid jump')
    q, r = divmod(grid, d)
    return [d]*q + ([r] if r else [])


def anneal_stages(prior, base, jumps):
    # Refresh to the NEW target at each stage. This is a genuine invariant
    # Markov kernel, with a different probability at each temperature.
    k = 0
    stages = []
    for d in jumps:
        k += d
        a, b = (1-prior)*base[0]**k, prior*base[1]**k
        posterior = b/(a+b)
        stages.append(((base[0]**d, base[1]**d), (posterior, posterior)))
    return stages


class AnnealingTests(unittest.TestCase):
    def test_grid_decisions_and_no_plan(self):
        self.assertEqual(select_jump([Q(1), Q(2)], 3, Q(7, 5)), 2)
        self.assertEqual(select_jump([Q(1), Q(2)], 3, Q(9, 5)), 1)
        self.assertEqual(select_jump([Q(1), Q(2)], 3, Q(1)), 3)
        self.assertIsNone(select_jump([Q(1), Q(2)], 3, Q(2)))
        self.assertIsNone(select_jump([Q(0), Q(0)], 3, Q(1)))
        self.assertIsNone(select_jump([], 3, Q(1)))
        self.assertIsNone(select_jump([Q(1), Q(2)], 0, Q(1)))

    def test_partition_has_exact_terminal_temperature(self):
        for K in range(1, 21):
            for d in range(1, K+1):
                plan = partition(K, d)
                self.assertEqual(sum(plan), K)
                self.assertTrue(all(0 < k <= d for k in plan))
        self.assertEqual(partition(5, 2), [2, 2, 1])

    def test_invariant_mutation_at_new_temperature(self):
        p, base, K = Q(1, 3), (Q(1), Q(2)), 3
        target = ((1-p)*base[0]**K, p*base[1]**K)
        for d in range(1, K+1):
            stages = anneal_stages(p, base, partition(K, d))
            for n in (1, 2, 3):
                law = particle_law(n, p, stages)
                self.assertEqual(sum(law.values()), 1)
                self.assertEqual(sum(z*r for (_, z), r in law.items()), sum(target))
                self.assertEqual(sum(z*k/n*r for (k, z), r in law.items()), target[1])

    def test_independent_pilot_mixture_is_unbiased(self):
        p, base, K, n = Q(1, 3), (Q(1), Q(2)), 3, 3
        # Any independent mixture over successful schedules is valid.
        pilots = ((Q(1, 4), 1), (Q(1, 4), 2), (Q(1, 2), 3))
        mean_evidence = Q(0)
        mean_numerator = Q(0)
        for prob, d in pilots:
            law = particle_law(n, p, anneal_stages(p, base, partition(K, d)))
            mean_evidence += prob*sum(z*r for (_, z), r in law.items())
            mean_numerator += prob*sum(z*k/n*r for (k, z), r in law.items())
        self.assertEqual(mean_evidence, Q(10, 3))
        self.assertEqual(mean_numerator, Q(8, 3))

    def test_adapting_on_production_particles_can_bias_evidence(self):
        # One particle: choose full jump if state is one; otherwise split.
        # Each fixed plan uses exactly invariant refresh kernels and is
        # unbiased. The selection based on the production particle is not.
        p, base = Q(1, 3), (Q(1), Q(2))
        true_z = (1-p)*base[0]**2 + p*base[1]**2
        for plan in ([1, 1], [2]):
            law = particle_law(1, p, anneal_stages(p, base, plan))
            self.assertEqual(sum(z*r for (_, z), r in law.items()), true_z)
        next_p = p*base[1]/((1-p)*base[0]+p*base[1])
        biased = (1-p)*base[0]*((1-next_p)*base[0]+next_p*base[1]) + p*base[1]**2
        self.assertEqual(true_z, Q(2))
        self.assertEqual(biased, Q(7, 3))
        self.assertNotEqual(biased, true_z)


if __name__ == '__main__':
    unittest.main()

"""Independent exact-arithmetic checks for the new reference contracts."""
from fractions import Fraction as Q
from itertools import product
import unittest


class LaterContracts(unittest.TestCase):
    def test_collapsed_offspring(self):
        pop = (0, 0, 1)
        potential = (Q(2, 3), Q(5, 7))
        mutation = ((Q(1, 4), Q(3, 4)), (Q(4, 5), Q(1, 5)))
        weights = [potential[x] for x in pop]
        total = sum(weights)
        collapsed = [sum(w * mutation[x][y] for x, w in zip(pop, weights)) / total for y in range(2)]
        self.assertEqual(sum(collapsed), 1)
        for out in product(range(2), repeat=len(pop)):
            joint = Q(1)
            for y in out:
                joint *= collapsed[y]
            direct = Q(0)
            for ancestors in product(range(len(pop)), repeat=len(pop)):
                term = Q(1)
                for a, y in zip(ancestors, out):
                    term *= weights[a] * mutation[pop[a]][y] / total
                direct += term
            self.assertEqual(joint, direct)

    def test_smc_two_stage_evidence(self):
        # Two particles initialized independently from a two-state law.
        probs = (Q(1, 3), Q(2, 3))
        stages = [((Q(2), Q(3)), ((Q(1, 2), Q(1, 2)), (Q(1, 4), Q(3, 4)))),
                  ((Q(1, 5), Q(4)), ((Q(1), Q(0)), (Q(0), Q(1))))]
        masses = probs
        for w, q in stages:
            masses = tuple(sum(masses[x] * w[x] * q[x][y] for x in range(2)) for y in range(2))
        expected = sum(masses)
        paths = { (p, Q(1)): probs[p[0]]*probs[p[1]] for p in product(range(2), repeat=2)}
        for w, q in stages:
            new = {}
            for (p,z), prob in paths.items():
                total = sum(w[x] for x in p)
                if total == 0:
                    key = (p, Q(0))
                    new[key] = new.get(key, Q(0)) + prob
                    continue
                mass = [sum(w[x]*q[x][y] for x in p)/total for y in range(2)]
                for out in product(range(2), repeat=2):
                    key = (out, z*total/2)
                    new[key] = new.get(key, Q(0)) + prob*mass[out[0]]*mass[out[1]]
            paths = new
        self.assertEqual(sum(paths.values()), 1)
        self.assertEqual(sum(z*pr for (_,z),pr in paths.items()), expected)

    def test_real_weight_extinction(self):
        p = (0, 1)
        w = (Q(0), Q(0))
        self.assertEqual(sum(w[x] for x in p), 0)
        self.assertEqual(Q(3)*sum(w[x] for x in p)/2, 0)

    def test_stochastic_ascent_error(self):
        eta, L = Q(1, 8), Q(2)
        for g,v,w in product([Q(i, 3) for i in range(-4, 5)], repeat=3):
            err = (w-v)**2
            model = eta*g*w-L*eta**2*w**2/2
            lower = eta*g*v-eta*g*g/4-eta*err-L*eta**2*(v*v+err)
            self.assertGreaterEqual(model, lower)

    def test_unbiased_noisy_gradient_with_biased_rounding(self):
        g, eta, L = Q(2), Q(1, 8), Q(2)
        v = (Q(1),Q(3)); w = (Q(5,4),Q(13,4))
        variance = sum((x-g)**2 for x in v)/2
        err = max((x-y)**2 for x,y in zip(v,w))
        gain = sum(eta*g*x-L*eta**2*x*x/2 for x in w)/2
        bound = eta*g*g/2-L*eta**2*variance-(eta+L*eta**2)*err
        self.assertGreaterEqual(gain, bound)

    def test_rational_rotations(self):
        for t in (Q(0), Q(1, 3), Q(-2, 7), Q(1), Q(13)):
            c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
            self.assertEqual(c*c+s*s, 1)
        # [[2,1],[1,2]] has equal diagonal, and t=1/2 reduces off-diagonal mass.
        t=Q(1,2); c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
        self.assertLess(2*(c*c-s*s)**2, 2)

    def test_gradient_fallback_bound(self):
        for gr,w in product([Q(i, 4) for i in range(-8,9)], repeat=2):
            if w == 0 or gr*w < 3*w*w/4 or gr*gr > 4*w*w:
                continue
            eta, L = Q(1,2),Q(2)
            decrease = eta*gr*w - L*eta**2*w*w/2
            self.assertGreaterEqual(decrease, eta*gr*gr/16)
            self.assertGreater(decrease, 0)

    def test_radius_bounds(self):
        for r in [Q(-1),Q(0),Q(1,5),Q(100)]:
            for accepted in (False, True):
                out = min(Q(10),max(Q(1,10),(Q(2) if accepted else Q(1,2))*r))
                self.assertLessEqual(Q(1,10),out)
                self.assertLessEqual(out,Q(10))

if __name__ == '__main__':
    unittest.main()

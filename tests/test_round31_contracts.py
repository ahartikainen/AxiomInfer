"""Independent exact-arithmetic cross-checks, not Lean proof evidence."""
from fractions import Fraction as Q
import unittest


def contains(box, x):
    return box[0] <= x <= box[1]


def classify(box, domain):
    if domain[0] <= box[0] and box[1] <= domain[1]:
        return True
    if box[1] < domain[0] or domain[1] < box[0]:
        return False
    return None


class BranchConstructionTests(unittest.TestCase):
    def test_strict_uniform_linear_domains(self):
        # q,p in [-1/4,1/4], force=q, velocity=r, eps=1/2.
        # The kick range is [-5/16,5/16], inside [-1,1].
        # The drift range is [-3/4,3/4], inside [-2,2].
        for q in (Q(-1, 4), Q(0), Q(1, 4)):
            for p in (Q(-1, 4), Q(0), Q(1, 4)):
                r = p - q / 4
                self.assertLess(abs(r), 1)
                for rr in (Q(-1), r, Q(1)):
                    self.assertLess(abs(q + rr / 2), 2)

    def test_classifier_does_not_exclude_overlap(self):
        domain = (Q(-1), Q(1))
        self.assertIs(classify((Q(-1), Q(1)), domain), True)
        self.assertIs(classify((Q(2), Q(3)), domain), False)
        self.assertIsNone(classify((Q(1), Q(2)), domain))
        self.assertIsNone(classify((Q(-2), Q(-1)), domain))

    def test_projection_nonexpansive(self):
        for i in range(-20, 21):
            x = Q(i, 4)
            z = max(Q(-1), min(Q(2), x))
            for j in range(-4, 9):
                y = Q(j, 4)
                self.assertLessEqual(abs(z - y), abs(x - y))

    def test_residual_bound_and_iteration(self):
        root = Q(1, 2)
        c = Q(1, 2)
        e = Q(1, 256)
        x = Q(0)
        for n in range(1, 17):
            x = max(Q(-2), min(Q(2), x / 2 + Q(1, 4) + e))
            self.assertLessEqual(abs(x - root), c**n * root + e / (1 - c))
            radius = abs(x - (x / 2 + Q(1, 4))) / (1 - c)
            self.assertTrue(contains((x - radius, x + radius), root))

    def test_exact_residual_bracket(self):
        x = Q(0)
        for _ in range(2):
            x = x / 2 + Q(1, 4)
        radius = abs(x - (x / 2 + Q(1, 4))) / Q(1, 2)
        self.assertEqual((x - radius, x + radius), (Q(1, 4), Q(1, 2)))


if __name__ == "__main__":
    unittest.main()

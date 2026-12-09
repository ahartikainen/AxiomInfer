"""Independent exact-arithmetic checks for finite retry and lazy kernels."""
from fractions import Fraction as F
from itertools import product
import unittest
import math


class Round11Contracts(unittest.TestCase):
    def test_bounded_retry_mass(self):
        for p in (F(0),F(1,5),F(3,4),F(1)):
            for n in range(7):
                mass = sum(math.prod(p if b else 1-p for b in seq)
                           for seq in product((False,True),repeat=n) if any(seq))
                self.assertEqual(mass,1-(1-p)**n)

    def test_first_success_distribution(self):
        # Two accepted outcomes, one reject outcome; check finite retries.
        law = {None:F(1,4), -2:F(1,4), 3:F(1,2)}
        for n in range(1,6):
            out = {k:F(0) for k in law}
            for seq in product(law, repeat=n):
                first = next((v for v in seq if v is not None),None)
                out[first] += math.prod(law[v] for v in seq)
            success = 1-law[None]**n
            self.assertEqual(out[None],1-success)
            self.assertEqual(out[-2],success/3)
            self.assertEqual(out[3],2*success/3)

    def test_joint_retry_success_and_conditional_law(self):
        law = {None:F(1,4),-2:F(1,4),3:F(1,2)}
        for d in range(5):
            mass = sum(math.prod(law[v] for v in seq)
                       for seq in product(law,repeat=d) if None not in seq)
            self.assertEqual(mass,F(3,4)**d)
            for seq in product((-2,3),repeat=d):
                self.assertEqual(math.prod(law[v] for v in seq),
                                 mass*math.prod(law[v]/F(3,4) for v in seq))

    def test_lazy_invariance(self):
        # A nonuniform target and a nontrivial reversible kernel.
        pi = (F(1,3),F(2,3))
        kernel = ((F(1,2),F(1,2)),(F(1,4),F(3,4)))
        for a in (F(0),F(1,10),F(3,4),F(1)):
            lazy = [[a*kernel[i][j]+(1-a)*(i==j) for j in range(2)] for i in range(2)]
            self.assertEqual([sum(row) for row in lazy],[1,1])
            self.assertEqual(tuple(sum(pi[i]*lazy[i][j] for i in range(2)) for j in range(2)),pi)
            self.assertEqual(pi[0]*lazy[0][1],pi[1]*lazy[1][0])

    def test_retry_budget_dimension(self):
        p = math.sqrt(2*math.pi)*math.exp(-0.5)/2
        for d in (1,10,100,1000):
            for n in (1,4,8,16):
                exhaustion = -math.expm1(d*math.log1p(-(1-p)**n))
                self.assertTrue(0 <= exhaustion <= min(1,d*(1-p)**n)+1e-14)


if __name__ == '__main__':
    unittest.main()

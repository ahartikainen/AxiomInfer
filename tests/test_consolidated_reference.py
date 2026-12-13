"""Independent fixture and scope-policy regression tests."""
import json
import unittest
from fractions import Fraction as F

from tools import consolidated_reference_cases as c
from tools import audit_pre_rust
from tools import audit_consolidated_reference as audit


class ConsolidatedTests(unittest.TestCase):
    def test_exact_fixtures(self):
        code, data = c.build()
        self.assertEqual((c.ROOT / c.TEST).read_text(), code)
        self.assertEqual((c.ROOT / c.DATA).read_text(), data)
        rows = json.loads(data)['cases']
        self.assertEqual(len(rows), len({r['id'] for r in rows}))
        self.assertEqual(len(rows), sum(line.startswith('#guard ') for line in code.splitlines()))
        self.assertEqual({r['suite'] for r in rows}, {'oracle','optimization','nuts-tree','smc-pilot','spectral','checkpoint','source'})

    def test_matrix_oracle(self):
        self.assertEqual(c.bfgs_dense((F(1),F(2)), []), (-1,-2))
        for h in (F(1,8), F(1), F(2)):
            self.assertEqual(c.exact_phase(c.exact_phase((F(1),F(-2)),h),-h),(1,-2))

    def test_pilot_grid(self):
        grid=[F(1),F(3,4),F(1,2),F(1,4)]
        self.assertEqual(c.pilot_oracle((F(1),F(4)),[0,1],F(1,2),grid,1),[1])
        self.assertIsNone(c.pilot_oracle((F(1),F(4)),[0,1],F(1),grid,4))

    def test_no_readiness_promotion(self):
        reg=audit_pre_rust.check(c.ROOT)
        self.assertEqual(reg['deferred_case_count'],26)
        self.assertFalse(reg['ready_for_full_rust'])
        self.assertFalse(reg['native_l4'])
        self.assertEqual(reg['open_pre_rust_gates'],126)
        self.assertEqual(reg['case_count'],1037)

    def test_axiom_inventory_rejects_missing_or_unexpected(self):
        with self.assertRaises(ValueError):
            audit.axiom_inventory('', ['foo'])
        with self.assertRaises(ValueError):
            audit.axiom_inventory("'AxiomInfer.PreRustReference.foo' depends on axioms: [sorryAx]", ['foo'])
        self.assertEqual(audit.axiom_inventory("'AxiomInfer.PreRustReference.foo' does not depend on any axioms",['foo']),{'AxiomInfer.PreRustReference.foo':[]})


if __name__ == '__main__': unittest.main()

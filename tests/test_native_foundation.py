"""Inventory and rejection tests; synthetic MIR snippets are not proof evidence."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from tools import l4_native_plan as plan
from tools import native_foundation_audit as audit


class NativeFoundationTests(unittest.TestCase):
    def test_every_gate_retained(self):
        data=plan.check()
        self.assertEqual(data['counts'],{'scopes':63,'major_obligations':32,'acceptance_specs':26,
            'reference_numerical_gates':126,'native_gates':252,'open_gates':378,'native_candidates':10,'native_l4':0})
        self.assertTrue(all(x['status']=='open' for x in data['gate_tasks']))
        ids={x['id'] for x in data['gate_tasks']}
        self.assertEqual(len(ids),378)
        self.assertTrue(all(set(x['depends_on'])<=ids for x in data['gate_tasks']))
        self.assertTrue(all(x['native_refinement']=='open' for x in data['native_functions']))
        self.assertTrue(all(x['status']=='open' for x in data['acceptance_specs']))

    def test_frozen_cross_language_inventory(self):
        self.assertEqual(audit.check_fixtures(),577)
        rows=json.loads((plan.ROOT/'verification/round93/fixtures.json').read_text())['cases']
        self.assertEqual(set(x['kind'] for x in rows),set(plan.FUNCTIONS))
        self.assertEqual(len({x['id'] for x in rows}),577)

    @staticmethod
    def synthetic_mir():
        template=(plan.ROOT/audit.TEMPLATE).read_text()
        # Non-template functions are only inventoried: no semantics claimed.
        return '\n'.join(template.replace('@FUNCTION@',n).replace('@OP@',n[:-2]).replace('@INSTRUCTION@',n[:-2].capitalize())
                         if n in ('add64','sub64','mul64') else f'fn {n}() {{\n    return;\n}}\n' for n in plan.FUNCTIONS)

    def test_template_fails_closed(self):
        text=self.synthetic_mir()
        result=audit.mir_inventory(text)
        self.assertEqual(sum(r['status']=='exact_template_match' for r in result.values()),3)
        self.assertEqual(sum(r['status']=='inventory_only' for r in result.values()),7)
        for changed in [text.replace('AddWithOverflow','SubWithOverflow',1),
                        text.replace('[0: bb4, otherwise: bb2]','[0: bb2, otherwise: bb4]',1),
                        text.replace('Option::<i64>::None','Option::<i64>::Some(copy _3)',1),
                        text.replace('fn mh64(', 'fn unknown('),text+self.synthetic_mir()]:
            with self.assertRaises(ValueError):audit.mir_inventory(changed)

    def test_wrong_compiler_rejected(self):
        ok=f'release: {audit.VERSION}\ncommit-hash: {audit.REVISION}\nhost: {audit.TARGET}\n'
        audit.check_version(ok)
        with self.assertRaises(ValueError):audit.check_version(ok.replace(audit.VERSION,'1.99.0'))

if __name__=='__main__': unittest.main()

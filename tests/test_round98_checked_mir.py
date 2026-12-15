"""Static source/fixture binding checks, separate from the Lean kernel audit."""
import hashlib
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from tools import hosted_pre_rust as hosted
from tools import l4_native_plan
from tools import native_foundation_cases as base
from tools import native_mir_bridge as bridge
from tools import round98_cases as cases


class CheckedMirTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw, cls.bodies = cases.body_texts()
        cls.code, cls.data = cases.build()
        cls.rows = json.loads(cls.data)['cases']
        cls.plan, _, _ = hosted.make_plan('round98-checked-mir')

    def test_exact_body_binding(self):
        module = bridge.bodies(self.raw.decode())
        self.assertEqual(self.bodies, {op: module[op+'64'] for op in cases.OPS})
        self.assertEqual(json.loads(self.data)['reviewed_mir_sha256'], hashlib.sha256(self.raw).hexdigest())
        for op, text in self.bodies.items():
            self.assertEqual(json.loads(self.data)['bodies'][op], hashlib.sha256(text.encode()).hexdigest())
        self.assertEqual((cases.ROOT/cases.BODIES).read_text(), cases.body_source(self.bodies))

    def test_frozen_guards_and_proofs(self):
        self.assertEqual((cases.ROOT/cases.TEST).read_text(), self.code)
        self.assertEqual((cases.ROOT/cases.DATA).read_text(), self.data)
        self.assertEqual(len(self.rows), 300)
        self.assertEqual(len(self.plan['theorems']), 20)
        self.assertEqual(set(self.plan['theorems']) & {cases.PREFIX+op+'_decoded' for op in cases.OPS},
                         {cases.PREFIX+op+'_decoded' for op in cases.OPS})
        self.assertEqual({d['module'] for d in self.plan['dependencies']},
                         {'AxiomInferRound98.CheckedMir', 'AxiomInferRound98.Bodies'})

    def test_original_signed_vectors_unchanged(self):
        _, old, _ = base.render()
        orig = [r for r in json.loads(old)['cases'] if r['kind'] in {'add64', 'sub64', 'mul64'}]
        replay = [r for r in self.rows if r['original_case'] is not None]
        self.assertEqual(len(replay), 243)
        self.assertEqual([(r['id'], r['kind'], r['args'], r['expected']) for r in orig],
                         [(r['original_case'], r['kind'], r['args'], r['expected']) for r in replay])

    def test_corrupted_body_rejection_inventory(self):
        bad = [r for r in self.rows if r['kind'].startswith('reject_')]
        self.assertEqual(len(bad), 42)
        self.assertEqual(len({(r['kind'], r['args'][0]) for r in bad}), 42)
        self.assertTrue(all(r['expected'] is True and '.isNone' in r['guard'] for r in bad))
        self.assertEqual(sum(r['kind']=='raw_normalization' for r in self.rows), 3)

    def test_generator_rejects_body_drift(self):
        changed = dict(self.bodies)
        changed['add'] += '\n'
        with patch.object(cases, 'body_texts', return_value=(self.raw, changed)):
            with self.assertRaisesRegex(ValueError, 'body source drift'):
                cases.build()

    def test_certification_not_promoted(self):
        count = l4_native_plan.check()['counts']
        self.assertEqual(count['open_gates'], 378)
        self.assertEqual(count['native_l4'], 0)


if __name__ == '__main__':
    unittest.main()

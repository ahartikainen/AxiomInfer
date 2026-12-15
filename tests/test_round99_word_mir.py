"""Independent static bindings for the staged word-MIR suite."""
import collections
import hashlib
import json
import unittest
from unittest.mock import patch

from tools import hosted_pre_rust as hosted
from tools import l4_native_plan
from tools import native_foundation_cases as base
from tools import round99_cases as cases


class WordMirTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bodies = cases.body_texts()
        cls.code, cls.data = cases.build()
        cls.rows = json.loads(cls.data)['cases']
        cls.plan, _, _ = hosted.make_plan('round99-word-mir')

    def test_pinned_mir_and_generated_sources(self):
        self.assertEqual(hashlib.sha256((cases.ROOT/cases.TEMPLATE).read_bytes()).hexdigest(), cases.MIR_SHA)
        self.assertEqual((cases.ROOT/cases.SYNTAX).read_text(), cases.syntax_source(self.bodies))
        self.assertEqual((cases.ROOT/cases.BODIES).read_text(), cases.body_source(self.bodies))
        self.assertEqual((cases.ROOT/cases.TEST).read_text(), self.code)
        self.assertEqual((cases.ROOT/cases.DATA).read_text(), self.data)

    def test_each_body_instruction_has_a_mapping(self):
        for k,t in self.bodies.items():
            _,tokens,blocks=cases.body_parts(k,t)
            self.assertTrue(set(cases.MAP[k]) <= set(tokens))
            self.assertEqual(len(blocks), {'rank':9,'encode':3,'decode':1}[k])
            with self.assertRaises((KeyError,ValueError)):
                cases.body_parts(k,t.replace('return;', 'unexpected_instruction;', 1))

    def test_exact_frozen_inventory(self):
        self.assertEqual(len(self.rows),264)
        self.assertEqual(len(self.plan['theorems']),80)
        self.assertEqual({d['module'] for d in self.plan['dependencies']},
                         {p.with_suffix('').as_posix().replace('/','.') for p in cases.SOURCES})
        for k in cases.FUNCTIONS:
            for name in (k+'_decoded',k+'_lines_refine',k+'_text_refines',k+'_graph_exec','accepted_'+k+'_refines'):
                self.assertIn(cases.PREFIX+name,self.plan['theorems'])

    def test_original_vectors_unchanged(self):
        _,old,_=base.render()
        original=[r for r in json.loads(old)['cases'] if r['kind'] in cases.FUNCTIONS.values()]
        replay=[r for r in self.rows if r['original_case'] is not None]
        self.assertEqual(len(replay),75)
        self.assertEqual([(r['id'],r['kind'],r['args'],r['expected']) for r in original],
                         [(r['original_case'],r['kind'],r['args'],r['expected']) for r in replay])

    def test_corrupted_bodies(self):
        bad=[r for r in self.rows if r['kind'].startswith('reject_')]
        self.assertEqual(len(bad),173)
        self.assertEqual(len({r['guard'] for r in bad}),len(bad))
        self.assertTrue(all(r['expected'] is True and '.isNone' in r['guard'] for r in bad))
        count=collections.Counter(r['kind'] for r in self.rows)
        self.assertEqual(count['raw_normalization'],3)
        self.assertEqual(count['raw_decode'],3)

    def test_source_drift_fails_closed(self):
        altered=dict(self.bodies)
        altered['rank']+='\nunreachable;'
        with patch.object(cases,'body_texts',return_value=altered):
            with self.assertRaises((KeyError,ValueError)):
                cases.build()

    def test_no_l4_promotion(self):
        counts=l4_native_plan.check()['counts']
        self.assertEqual(counts['native_l4'],0)
        self.assertEqual(counts['open_gates'],378)


if __name__ == '__main__':
    unittest.main()

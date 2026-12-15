"""The visualization must never silently omit or promote a registered item."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest
from unittest.mock import patch
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location('verification_atlas', ROOT/'scripts/update_verification_progress.py')
atlas = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(atlas)


class VerificationProgressTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.contexts = atlas.plans()
        cls.data = atlas.build(cls.contexts)
        cls.views = {v['id']:v['items'] for v in cls.data['views']}

    def test_complete_live_scope_and_gate_inventory(self):
        levels = atlas.load('verification/levels.json')['components']
        coverage = atlas.load('verification/l4-coverage.json')['components']
        self.assertEqual({r['id']:r['level'] for r in levels}, {r['id']:r['level'] for r in self.views['maturity']})
        self.assertEqual({f"{r['id']}:{g}" for r in coverage for g in r['gate_status']}, {r['id'] for r in self.views['gates']})
        self.assertEqual(len(self.views['gates']), len({r['id'] for r in self.views['gates']}))
        self.assertTrue(all(r['level'] is None for v in self.data['views'] if v['id']!='maturity' for r in v['items']))

    def test_complete_hosted_guard_and_theorem_inventory(self):
        self.assertEqual({(s,c) for s,(p,_,_) in self.contexts.items() for c in atlas.case_ids(p)}, {(r['group'],r['id']) for r in self.views['guards']})
        self.assertEqual({(s,t) for s,(p,_,_) in self.contexts.items() for t in p['theorems']}, {(r['group'],r['id']) for r in self.views['audits']})
        self.assertEqual(set(self.contexts), {r['id'] for r in self.views['suites']})

    def test_complete_remaining_inventories(self):
        self.assertEqual({r['id'] for r in atlas.load('verification/obligations.json')['obligations']}, {r['id'] for r in self.views['obligations']})
        self.assertEqual({r['id'] for r in atlas.load('verification/pre-rust/deferred-cases.json')['cases']}, {r['id'] for r in self.views['acceptance']})
        self.assertEqual({r['theorem'] for r in atlas.load('verification/proofs.json')['theorems']}, {r['id'] for r in self.views['core']})
        self.assertEqual(set(atlas.l4_native_plan.FUNCTIONS), {r['id'] for r in self.views['native']})
        self.assertEqual({r['id'] for r in atlas.load('research/proof-batches/bank.json')['problems']}, {r['id'] for r in self.views['bank']})

    def test_no_promotion_from_matching_evidence(self):
        self.assertEqual(self.data['counts']['l4'], 0)
        self.assertEqual(self.data['counts']['open_gates'],len(self.views['gates']))
        self.assertFalse(any(r['level']=='L4' for v in self.data['views'] for r in v['items']))
        self.assertEqual(atlas.PALETTE['L4'],'#26985b')
        self.assertTrue(all(r['status']=='open' for r in self.views['gates']))

    def test_changed_plan_does_not_inherit_matching_pass(self):
        contexts=copy.deepcopy(self.contexts)
        suite=next(iter(contexts)); contexts[suite][0]['source_sha256']['lean-toolchain']='0'*64
        d=atlas.build(contexts)
        r=next(r for v in d['views'] if v['id']=='suites' for r in v['items'] if r['id']==suite)
        self.assertNotEqual(r['evidence'],'campaign')

    def test_historical_totals_and_checked_mir_inventory(self):
        counts = self.data['counts']
        last = self.data['runs'][-1]
        self.assertEqual((counts['reviewed_guards'], counts['reviewed_audits']),
                         (last['guards'], last['theorem_audits']))
        for r in self.views['native']:
            if r['id'] in ('add64','sub64','mul64'):
                self.assertIn('round98-checked-mir', r['depends_on'])
                self.assertTrue(any(t.endswith(r['id'][:-2]+'_decoded') for t in r['theorems']))
                self.assertIsNone(r['level'])
        for r in self.views['native']:
            word_ops={'bounded_rank':'rank','encode_address':'encode','decode_address':'decode'}
            if r['id'] in word_ops:
                self.assertIn('round99-word-mir', r['depends_on'])
                self.assertTrue(any(t.endswith(word_ops[r['id']]+'_decoded') for t in r['theorems']))
                self.assertIsNone(r['level'])

    def test_illegal_registration_rejected(self):
        original=atlas.load('verification/levels.json');original['components'][0]['level']='L4'
        raw=atlas.raw
        with patch.object(atlas,'raw',side_effect=lambda p: json.dumps(original).encode() if str(p)=='verification/levels.json' else raw(p)):
            with self.assertRaisesRegex(ValueError,'native certification schema'):
                atlas.build(self.contexts)

    def test_generated_files_current_and_safe(self):
        files=atlas.outputs(self.data)
        for path,text in files.items(): self.assertEqual((ROOT/path).read_bytes(),text.encode(),f'stale atlas: {path}')
        svg=ET.fromstring(files[atlas.SVG]);ns={'s':'http://www.w3.org/2000/svg'}
        self.assertFalse(svg.findall('.//s:script',ns))
        self.assertEqual(len(svg.findall('.//s:circle',ns)),9+sum(len(self.views[v]) for v in ('maturity','gates','obligations','acceptance','native','suites')))
        self.assertNotIn('__AXIOMINFER_PROGRESS_DATA__',files[atlas.HTML])
        self.assertIn('verification-progress.svg',files['README.md'])


if __name__=='__main__':
    unittest.main()

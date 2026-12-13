"""Inventory and fail-closed conformance audit regressions."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import audit_pre_rust as audit, pre_rust_fixtures as fixtures
from tools import proof_batch as pb


class PreRustTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = audit.check()

    def test_inventory(self):
        r=self.registry
        self.assertEqual(r['scope_count'],63)
        self.assertEqual(r['obligation_count'],32)
        self.assertEqual(r['open_pre_rust_gates'],126)
        self.assertEqual(set(r['groups']),set(fixtures.IMPORTS))
        self.assertEqual(r['case_count'],sum(g['case_count'] for g in r['groups'].values()))
        self.assertEqual(r['case_count'],1037)
        self.assertGreaterEqual(r['deferred_case_count'],20)
        self.assertTrue(all(s['related_fixture_ids'] for s in r['scopes']))
        self.assertEqual(len(r['scopes']),len({s['id'] for s in r['scopes']}))
        self.assertTrue(all(s['additional_required_checks'] for s in r['scopes']))

    def test_portable_ids(self):
        r=self.registry
        cases=[c for rows in fixtures.cases().values() for c,_ in rows]
        ids={c['id'] for c in cases}
        self.assertEqual(len(ids),len(cases))
        for s in r['scopes']:
            self.assertLessEqual(set(s['related_fixture_ids']),ids)
        self.assertEqual(r['fixtures_sha256'],pb.digest(audit.ROOT/fixtures.FIXTURES))

    def test_deferred_cases_never_count_as_executed(self):
        r=self.registry
        d=pb.read(audit.ROOT/'verification/pre-rust/deferred-cases.json')['cases']
        self.assertEqual(r['deferred_case_count'],len(d))
        self.assertEqual(r['deferred_case_ids'],sorted(c['id'] for c in d))
        self.assertTrue(all(c['status']=='blocked_reference_acceptance' for c in d))
        self.assertEqual({c['suite'] for c in d},{s for s,v in r['remaining_suites'].items() if v['stage']=='reference'})
        ids={c['id'] for rows in fixtures.cases().values() for c,_ in rows}
        self.assertTrue(ids.isdisjoint(r['deferred_case_ids']))

    def test_not_ready_even_if_planned_status_edited(self):
        r=deepcopy(self.registry)
        r['open_pre_rust_gates']=0
        for v in r['remaining_suites'].values(): v['status']='passed'
        self.assertFalse(audit.readiness(r)['ready_for_full_rust'])
        self.assertEqual(audit.readiness(r)['status'],'blocked_reference_review')

    def test_stale_registry(self):
        r=deepcopy(self.registry); r['case_count']-=1
        with patch.object(audit,'expected',return_value=r):
            with self.assertRaisesRegex(ValueError,'requirements differ'):
                audit.check()

    def test_duplicate_ids(self):
        with self.assertRaisesRegex(ValueError,'duplicate'):
            audit.indexed([{'id':'one'},{'id':'one'}])

    def test_missing_import_rejected(self):
        with self.assertRaisesRegex(ValueError,'missing reference import'):
            audit.dependency_plan(audit.ROOT,['AxiomInfer.NoSuchModule'])

    def test_dependency_topological_order(self):
        deps=self.registry['dependency_plan']
        names=[d['module'] for d in deps]
        self.assertEqual(len(names),len(set(names)))
        self.assertTrue(all(pb.digest(audit.ROOT/d['path'])==d['sha256'] for d in deps))
        for g in self.registry['groups'].values():
            self.assertLessEqual({m for m in g['imports'] if m.startswith('AxiomInfer')},set(names))

    def test_failed_build_does_not_pass_cases(self):
        def execute(argv, log, timeout, root, env):
            log.parent.mkdir(parents=True,exist_ok=True)
            log.write_text('synthetic regression for failure reporting')
            return {'returncode':1 if argv[:2]==['lake','build'] else 0,'timeout':False}
        with tempfile.TemporaryDirectory() as d, patch.object(audit,'check',return_value=self.registry), \
             patch.object(pb,'verify_toolchain',return_value={}), patch.object(pb,'execute',side_effect=execute):
            result=audit.audit(Path(d)/'audit')
            self.assertEqual(result['status'],'incomplete')
            self.assertEqual(result['passed_cases'],0)
            self.assertEqual(result['error'],'core dependency build failed')
            self.assertTrue(all(g['status']=='not_run' for g in result['groups'].values()))
            self.assertFalse(result['readiness']['ready_for_full_rust'])

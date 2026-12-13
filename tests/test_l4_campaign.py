import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import audit_l4_campaign as ac, proof_batch as pb


class L4CampaignTests(unittest.TestCase):
    def test_inventory_and_native_boundary(self):
        r = ac.check()
        self.assertEqual(len(r['scopes']), r['scope_count'])
        self.assertEqual(len(r['obligations']), r['obligation_count'])
        self.assertEqual(r['open_gates'], 6 * r['scope_count'])
        self.assertEqual(r['native_l4'], [])
        self.assertEqual(r['provider_status'], 'unbound-planning-only')
        self.assertTrue(all(x['status'] == 'open-for-l4' for x in r['obligations']))
        self.assertEqual(len({n for m in r['modules'] for n in m['theorems']}),
                         sum(len(m['theorems']) for m in r['modules']))

    def test_dependency_order_and_hashes(self):
        r = ac.check()
        deps = [x['module'] for x in r['dependency_plan']]
        self.assertEqual(len(set(deps)), len(deps))
        self.assertLess(deps.index('AxiomInferConvergenceProvider.Log'), deps.index('AxiomInferGaussianProvider.Trial'))
        self.assertLess(deps.index('AxiomInferL4Campaign.RawSource'), deps.index('AxiomInferL4Campaign.RawTape'))
        for item in r['dependency_plan']:
            self.assertEqual(item['sha256'], pb.digest(ac.ROOT/ac.module_path(item['module'])))

    def test_stale_registry_fails_closed(self):
        original = pb.read(ac.ROOT/ac.REGISTRY)
        changed = json.loads(json.dumps(original))
        changed['modules'][0]['sha256'] = '0' * 64
        with patch.object(ac, 'expected', return_value=changed):
            with self.assertRaisesRegex(ValueError, 'differs from checkout'):
                ac.check()

    def test_missing_and_cyclic_project_import_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root/ac.module_path(ac.MODULES[0])
            path.parent.mkdir()
            path.write_text('import AxiomInfer.NoSuchModule\n', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'missing project import'):
                ac.sources(root)
            path.write_text('import '+ac.MODULES[0]+'\n', encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'cyclic source import'):
                ac.sources(root)

    def test_axiom_checker_requires_all_reports(self):
        with self.assertRaisesRegex(ValueError, 'missing axiom reports'):
            pb.parse_audit('', ['AxiomInfer.Campaign.example'])
        with self.assertRaisesRegex(ValueError, 'unexpected axioms'):
            pb.parse_audit("'AxiomInfer.Campaign.example' depends on axioms: [sorryAx]", ['AxiomInfer.Campaign.example'])

    def test_failed_build_cannot_promote(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'audit'
            with patch.object(pb, 'verify_toolchain', return_value={'test': True}), \
                    patch.object(pb, 'execute', return_value={'returncode': 1, 'timeout': False}):
                report = ac.audit(out)
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual(report['native_l4'], [])
            self.assertEqual(report['phase'], 'build')
            self.assertEqual(pb.read(out/'l4-campaign-audit.json'), report)

    def test_missing_olean_cannot_promote(self):
        def execute(argv, log, timeout, root, env):
            log.parent.mkdir(parents=True, exist_ok=True)
            log.write_text('', encoding='utf-8')
            return {'returncode': 0, 'timeout': False}
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'audit'
            with patch.object(pb, 'verify_toolchain', return_value={'test': True}), \
                    patch.object(pb, 'execute', side_effect=execute):
                report = ac.audit(out)
            self.assertEqual(report['status'], 'incomplete')
            self.assertIn('module failed:', report['error'])
            self.assertEqual(report['native_l4'], [])

    def test_historical_context_unchanged(self):
        historical = pb.read(ac.ROOT/'verification/rm-gaussian-provider-contracts.json')
        self.assertEqual(ac.check()['source_context'], historical['source_context'])


if __name__ == '__main__':
    unittest.main()

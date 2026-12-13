"""Audit and regression checks for initialized, fixed RMHMC policies."""
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

from tools import audit_rm_stable_provider as audit
from tools import proof_batch as pb
from tools import proof_batch_resume as resume
from tools import retain_rm_policy_audit as retained


class RMStableProviderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = audit.check()
        cls.prior = pb.read(pb.ROOT/retained.RECEIPT)

    def test_retained_dependency_and_scope(self):
        self.assertEqual(self.registry['policy_archive_sha256'], self.prior['archive_sha256'])
        self.assertEqual(self.registry['policy_registry_sha256'], self.prior['registry_sha256'])
        self.assertEqual(self.registry['source_context'], self.prior['source_context'])
        self.assertEqual(self.registry['native_l4'], [])
        self.assertEqual(self.prior['theorem_count'], 11)

    def test_inventory(self):
        self.assertEqual(tuple(row['module'] for row in self.registry['modules']), audit.MODULES)
        names = [name for row in self.registry['modules'] for name in row['theorems']]
        self.assertEqual(len(names), len(set(names)))
        for name in ('automatic_uniform_plans_sound', 'initialized_rm_policy_refines',
                     'smooth_hamiltonian_blocks_exist', 'initialize_smooth_rm_policy_sound'):
            self.assertIn('AxiomInfer.Provider.'+name, names)

    def test_prior_bank_preserved(self):
        self.assertEqual(resume.make_plan()['wanted'], [])

    def test_tampered_policy_log_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'modified.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                for name in src.namelist():
                    data = src.read(name)
                    if name == retained.PREFIX+'axioms.log':
                        data += b'changed\n'
                    dst.writestr(name, data)
            with self.assertRaisesRegex(ValueError, 'RM policy log mismatch'):
                retained.validate_archive(path)

    def test_nested_log_tamper_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'modified.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                for name in src.namelist():
                    data = src.read(name)
                    if name == retained.PREFIX+'round-trip/axioms.log':
                        data += b'changed\n'
                    dst.writestr(name, data)
            with self.assertRaisesRegex(ValueError, 'round trip log mismatch'):
                retained.validate_archive(path)

    def test_source_digest_drift_rejected(self):
        target = pb.ROOT/'AxiomInferStableProvider/Plans.lean'
        original = Path.read_bytes
        def changed(path):
            return original(path)+(b'\n-- changed' if path == target else b'')
        with patch.object(Path, 'read_bytes', changed):
            with self.assertRaisesRegex(ValueError, 'RM stable provider source registry differs'):
                audit.check()

    def test_failed_dependency_cannot_certify(self):
        with tempfile.TemporaryDirectory() as td, \
                patch.object(audit, 'check', return_value=self.registry), \
                patch.object(pb, 'verify_toolchain', return_value={}), \
                patch.object(audit.policy_audit, 'audit', return_value={'status': 'incomplete'}):
            path = Path(td)/'audit'
            report = audit.audit(path)
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual(report['native_l4'], [])
            self.assertIn('RM policy dependency audit failed', report['error'])
            self.assertEqual(report, pb.read(path/'rm-stable-provider-audit.json'))

    def test_workflow_and_smokes_bound(self):
        self.assertEqual(self.registry['smokes'], [
            {'path': p.as_posix(), 'sha256': pb.digest(pb.ROOT/p)} for p in audit.SMOKES])
        workflow = (pb.ROOT/'research/workflow-archive/rm-stable-provider-audit.yml').read_text()
        self.assertIn('name: AxiomInfer RMHMC stable policy audit', workflow)
        self.assertIn('workflow_dispatch:', workflow)
        self.assertNotIn('inputs:', workflow)
        self.assertIn('if: always()', workflow)
        self.assertIn('verification/rm-policy-audit-receipt.json', workflow)
        self.assertIn('verification/local/rm-stable-provider/**/olean/**', workflow)


if __name__ == '__main__':
    unittest.main()

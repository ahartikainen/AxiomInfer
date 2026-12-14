"""Bind the convergence proofs to the retained completion evidence."""
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

from tools import audit_rm_convergence_provider as audit
from tools import proof_batch as pb
from tools import proof_batch_resume as resume
from tools import retain_rm_completion_provider_audit as retained


class RMConvergenceProviderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = pb.read(pb.ROOT/retained.RECEIPT)
        cls.registry = pb.read(pb.ROOT/audit.REGISTRY)

    def test_source_registry(self):
        with patch.object(retained, 'check', return_value=self.prior):
            self.assertEqual(audit.check(), self.registry)
        self.assertEqual(self.registry['completion_archive_sha256'], pb.digest(pb.ROOT/retained.ARCHIVE))
        self.assertEqual(self.registry['completion_registry_sha256'], pb.digest(pb.ROOT/retained.audit.REGISTRY))
        self.assertEqual(self.registry['native_l4'], [])
        self.assertEqual(self.prior['theorem_count'], 13)

    def test_required_theorems(self):
        names = [name for row in self.registry['modules'] for name in row['theorems']]
        self.assertEqual(len(names), 19)
        self.assertEqual(len(names), len(set(names)))
        for name in ('joint_precision_finite_ae', 'precision_failure_mass_tendsto_zero',
                     'log_series_positive_sound', 'log_series_interval_sound', 'log_series_interval_tightening',
                     'provider_joint_completion_ae', 'provider_joint_failure_mass_tendsto_zero'):
            self.assertIn('AxiomInfer.Provider.'+name, names)

    def test_changed_source_rejected(self):
        target = pb.ROOT/'AxiomInferConvergenceProvider/Log.lean'
        original = Path.read_bytes
        def changed(path):
            return original(path)+(b'\n-- changed' if path == target else b'')
        with patch.object(retained, 'check', return_value=self.prior), patch.object(Path, 'read_bytes', changed):
            with self.assertRaisesRegex(ValueError, 'source registry differs'):
                audit.check()

    def test_failed_dependency_cannot_certify(self):
        with tempfile.TemporaryDirectory() as td, \
                patch.object(audit, 'check', return_value=self.registry), \
                patch.object(pb, 'verify_toolchain', return_value={}), \
                patch.object(audit.completion_audit, 'audit', return_value={'status': 'incomplete'}):
            out = Path(td)/'audit'
            report = audit.audit(out)
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual(report['native_l4'], [])
            self.assertIn('RM completion provider dependency audit failed', report['error'])
            self.assertEqual(report, pb.read(out/'rm-convergence-provider-audit.json'))

    def test_workflow_and_smokes(self):
        self.assertEqual(self.registry['smokes'], [
            {'path': p.as_posix(), 'sha256': pb.digest(pb.ROOT/p)} for p in audit.SMOKES])
        workflow = (pb.ROOT/'.github/workflows/development-audit.yml').read_text()
        self.assertIn('name: AxiomInfer development audit', workflow)
        self.assertIn('workflow_dispatch:', workflow)
        dispatch = workflow.split('\npermissions:', 1)[0].split('  workflow_dispatch:\n', 1)[1]
        self.assertEqual(dispatch, ('    inputs:\n      mode:\n'
                                    '        description: Verification mode (incremental reuses unchanged passing suites)\n'
                                    '        type: choice\n        options: [incremental, full]\n'
                                    '        default: incremental'))
        self.assertIn('if: always()', workflow)
        self.assertIn('verification/rm-convergence-provider-audit-receipt.json', workflow)
        self.assertIn('!verification/local/rm-gaussian-provider/**/olean/**', workflow)

    def test_previous_bank_unchanged(self):
        self.assertEqual(resume.make_plan()['wanted'], [])
        self.assertEqual(self.registry['source_context'], self.prior['source_context'])

    def test_tampered_completion_log_rejected(self):
        registry = pb.read(pb.ROOT/retained.audit.REGISTRY)
        prior = pb.read(pb.ROOT/retained.previous.RECEIPT)
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'bad.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                for name in src.namelist():
                    data = src.read(name)
                    if name == retained.PREFIX+'axioms.log':
                        data += b'changed\n'
                    dst.writestr(name, data)
            with patch.object(retained.audit, 'check', return_value=registry), \
                    patch.object(retained.previous, 'check', return_value=prior):
                with self.assertRaisesRegex(ValueError, 'RM completion provider log mismatch'):
                    retained.validate_archive(path)


if __name__ == '__main__':
    unittest.main()

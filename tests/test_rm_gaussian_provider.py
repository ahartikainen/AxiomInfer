"""Bind convergent Gaussian execution to the retained joint-source audit."""
import json
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

from tools import audit_rm_gaussian_provider as audit
from tools import retain_rm_convergence_provider_audit as retained
from tools import proof_batch as pb
from tools import proof_batch_resume as resume


class RMGaussianProviderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = pb.read(pb.ROOT/audit.REGISTRY)
        cls.prior = pb.read(pb.ROOT/retained.RECEIPT)

    def test_retained_full_audit(self):
        self.assertEqual(retained.check(), self.prior)
        self.assertEqual(self.prior['theorem_count'], 19)
        self.assertEqual(self.prior['native_l4'], [])

    def test_registry(self):
        self.assertEqual(audit.check(), self.registry)
        self.assertEqual(self.registry['convergence_archive_sha256'], pb.digest(pb.ROOT/retained.ARCHIVE))
        self.assertEqual(self.registry['source_context'], self.prior['source_context'])
        self.assertEqual(self.registry['native_l4'], [])
        names = [name for row in self.registry['modules'] for name in row['theorems']]
        self.assertEqual(len(names), len(set(names)))
        for name in ('gaussian_series_trial_sound', 'gaussian_series_trial_progress',
                     'gaussian_series_run_sound', 'gaussian_series_run_progress',
                     'gaussian_series_standard_box_sound', 'gaussian_series_standard_box_progress',
                     'provider_series_momentum_refresh_sound', 'provider_series_completion_box_sound'):
            self.assertIn('AxiomInfer.Provider.'+name, names)

    def test_source_change_rejected(self):
        target = pb.ROOT/'AxiomInferGaussianProvider/Trial.lean'
        original = Path.read_bytes
        def changed(path):
            return original(path)+(b'\n-- changed' if path == target else b'')
        with patch.object(Path, 'read_bytes', changed):
            with self.assertRaisesRegex(ValueError, 'source registry differs'):
                audit.check()
        self.assertEqual(audit.check(), self.registry)

    def test_tampered_prior_log_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'bad.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                for name in src.namelist():
                    data = src.read(name)
                    if name == retained.PREFIX+'axioms.log':
                        data += b'tampered\n'
                    dst.writestr(name, data)
            with self.assertRaisesRegex(ValueError, 'RM convergence provider log mismatch'):
                retained.validate_archive(path)

    def test_incomplete_prior_phase_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'incomplete.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                for name in src.namelist():
                    data = src.read(name)
                    if name == retained.PREFIX+'rm-convergence-provider-audit.json':
                        report = json.loads(data)
                        report['phase'] = 'final_registry_check'
                        data = json.dumps(report).encode()
                    dst.writestr(name, data)
            with self.assertRaisesRegex(ValueError, 'incomplete or incompatible convergence provider audit'):
                retained.validate_archive(path)

    def test_dependency_failure_does_not_certify(self):
        with tempfile.TemporaryDirectory() as td, \
                patch.object(audit, 'check', return_value=self.registry), \
                patch.object(pb, 'verify_toolchain', return_value={}), \
                patch.object(audit.convergence_audit, 'audit', return_value={'status': 'incomplete'}):
            out = Path(td)/'audit'
            report = audit.audit(out)
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual(report['native_l4'], [])
            self.assertIn('RM convergence provider dependency audit failed', report['error'])
            self.assertEqual(report, pb.read(out/'rm-gaussian-provider-audit.json'))

    def test_previous_bank_unchanged(self):
        self.assertEqual(resume.make_plan()['wanted'], [])
        self.assertEqual(pb.context(pb.ROOT)[0], self.prior['source_context'])

    def test_workflow_and_smokes(self):
        workflow = (pb.ROOT/'.github/workflows/development-audit.yml').read_text()
        self.assertIn('name: AxiomInfer development audit', workflow)
        dispatch = workflow.split('\npermissions:', 1)[0].split('  workflow_dispatch:\n', 1)[1]
        self.assertEqual(dispatch, ('    inputs:\n      mode:\n'
                                    '        description: Verification mode (incremental reuses unchanged passing suites)\n'
                                    '        type: choice\n        options: [incremental, full]\n'
                                    '        default: incremental'))
        self.assertIn('if: always()', workflow)
        self.assertIn('verification/rm-convergence-provider-audit-receipt.json', workflow)
        self.assertIn('!verification/local/rm-gaussian-provider/**/olean/**', workflow)
        self.assertEqual(self.registry['smokes'], [
            {'path': p.as_posix(), 'sha256': pb.digest(pb.ROOT/p)} for p in audit.SMOKES])


if __name__ == '__main__':
    unittest.main()

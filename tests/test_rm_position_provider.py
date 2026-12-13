"""Source binding, evidence, and failure-path checks for the position law."""
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

from tools import audit_rm_position_provider as audit
from tools import proof_batch as pb
from tools import retain_rm_stable_provider_audit as retained
from tools import proof_batch_resume as resume


class RMPositionProviderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # The workflow separately runs the full recursive retained-evidence
        # validation. Here exercise the new registry using the exact receipt.
        cls.prior = pb.read(pb.ROOT/retained.RECEIPT)
        cls.registry = pb.read(pb.ROOT/audit.REGISTRY)

    def test_source_registry(self):
        with patch.object(retained, 'check', return_value=self.prior):
            self.assertEqual(audit.check(), self.registry)
        self.assertEqual(self.registry['stable_archive_sha256'], pb.digest(pb.ROOT/retained.ARCHIVE))
        self.assertEqual(self.registry['stable_archive_sha256'], self.prior['archive_sha256'])
        self.assertEqual(self.registry['native_l4'], [])
        self.assertEqual(self.prior['theorem_count'], 14)

    def test_required_theorems(self):
        names = [name for row in self.registry['modules'] for name in row['theorems']]
        self.assertEqual(len(names), len(set(names)))
        for name in ('provider_momentum_factor_product', 'provider_gaussian_density',
                     'provider_joint_law', 'provider_position_kernel_invariant',
                     'provider_capped_position_law', 'provider_capped_kernel_invariant',
                     'provider_position_box_sound', 'provider_position_search_sound',
                     'position_precision_search_ae'):
            self.assertIn('AxiomInfer.Provider.'+name, names)

    def test_changed_source_rejected(self):
        target = pb.ROOT/'AxiomInferPositionProvider/Search.lean'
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
                patch.object(audit.stable_audit, 'audit', return_value={'status': 'incomplete'}):
            out = Path(td)/'audit'
            report = audit.audit(out)
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual(report['native_l4'], [])
            self.assertIn('RM stable provider dependency audit failed', report['error'])
            self.assertEqual(report, pb.read(out/'rm-position-provider-audit.json'))

    def test_workflow_and_smokes(self):
        self.assertEqual(self.registry['smokes'], [
            {'path': p.as_posix(), 'sha256': pb.digest(pb.ROOT/p)} for p in audit.SMOKES])
        workflow = (pb.ROOT/'research/workflow-archive/rm-position-provider-audit.yml').read_text()
        self.assertIn('name: AxiomInfer RMHMC position law audit', workflow)
        self.assertIn('workflow_dispatch:', workflow)
        self.assertNotIn('inputs:', workflow)
        self.assertIn('if: always()', workflow)
        self.assertIn('verification/rm-stable-provider-audit-receipt.json', workflow)
        self.assertIn('!verification/local/rm-position-provider/**/olean/**', workflow)

    def test_previous_bank_unchanged(self):
        self.assertEqual(resume.make_plan()['wanted'], [])
        self.assertEqual(self.registry['source_context'], self.prior['source_context'])

    def test_tampered_stable_log_rejected(self):
        # The historical dependency itself was validated separately; the
        # following mocks isolate the new archive/log checks.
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
                with self.assertRaisesRegex(ValueError, 'RM stable provider log mismatch'):
                    retained.validate_archive(path)


if __name__ == '__main__':
    unittest.main()

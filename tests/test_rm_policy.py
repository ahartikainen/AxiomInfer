"""Policy proof registry and historical round-trip evidence regression checks."""
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

from tools import audit_rm_policy as audit
from tools import proof_batch as pb
from tools import proof_batch_resume as resume
from tools import retain_rm_round_trip_audit as retained


class RMPolicyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = audit.check()
        cls.prior = retained.check()

    def test_retained_dependency_and_scope(self):
        self.assertEqual(self.registry['round_trip_archive_sha256'], self.prior['archive_sha256'])
        self.assertEqual(self.registry['round_trip_registry_sha256'], self.prior['registry_sha256'])
        self.assertEqual(self.registry['source_context'], self.prior['source_context'])
        self.assertEqual(self.registry['native_l4'], [])
        self.assertEqual(self.prior['theorem_count'], 12)

    def test_inventory(self):
        self.assertEqual(tuple(row['module'] for row in self.registry['modules']), audit.MODULES)
        names = [name for row in self.registry['modules'] for name in row['theorems']]
        self.assertEqual(len(names), 11)
        self.assertEqual(len(names), len(set(names)))
        self.assertIn('AxiomInfer.Provider.rm_policy_transition_sound', names)
        self.assertIn('AxiomInfer.Provider.rm_policy_phase_invariant', names)

    def test_prior_bank_preserved(self):
        self.assertEqual(resume.make_plan()['wanted'], [])

    def test_tampered_log_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'modified.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                for name in src.namelist():
                    data = src.read(name)
                    if name == retained.PREFIX+'axioms.log':
                        data += b'changed\n'
                    dst.writestr(name, data)
            with self.assertRaisesRegex(ValueError, 'round trip log mismatch'):
                retained.validate_archive(path)

    def test_nested_log_tamper_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'modified.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                for name in src.namelist():
                    data = src.read(name)
                    if name == retained.PREFIX+'root-provider/axioms.log':
                        data += b'changed\n'
                    dst.writestr(name, data)
            with self.assertRaisesRegex(ValueError, 'root provider log mismatch'):
                retained.validate_archive(path)

    def test_source_digest_drift_rejected(self):
        target = pb.ROOT/'AxiomInferPolicyProvider/Model.lean'
        original = Path.read_bytes
        def changed(path):
            return original(path)+(b'\n-- changed' if path == target else b'')
        with patch.object(Path, 'read_bytes', changed):
            with self.assertRaisesRegex(ValueError, 'RM policy source registry differs'):
                audit.check()

    def test_failed_dependency_cannot_certify(self):
        with tempfile.TemporaryDirectory() as td, \
                patch.object(audit, 'check', return_value=self.registry), \
                patch.object(pb, 'verify_toolchain', return_value={}), \
                patch.object(audit.trip_audit, 'audit', return_value={'status': 'incomplete'}):
            path = Path(td)/'audit'
            report = audit.audit(path)
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual(report['native_l4'], [])
            self.assertIn('RM round trip dependency audit failed', report['error'])
            self.assertEqual(report, pb.read(path/'rm-policy-audit.json'))

    def test_workflow_and_smoke_bound(self):
        self.assertEqual(self.registry['smoke']['sha256'], pb.digest(pb.ROOT/audit.SMOKE))
        workflow = (pb.ROOT/'research/workflow-archive/rm-policy-audit.yml').read_text()
        self.assertIn('name: AxiomInfer RMHMC policy audit', workflow)
        self.assertIn('workflow_dispatch:', workflow)
        self.assertNotIn('inputs:', workflow)
        self.assertIn('if: always()', workflow)
        self.assertIn('verification/rm-round-trip-audit-receipt.json', workflow)
        self.assertIn('verification/local/rm-policy/**/olean/**', workflow)


if __name__ == '__main__':
    unittest.main()

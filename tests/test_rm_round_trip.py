"""Round-trip source registry and audit failure-path regression checks."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from tools import audit_rm_round_trip as audit
from tools import proof_batch as pb
from tools import proof_batch_resume as resume
from tools import retain_rm_root_provider_audit as retained


class RMRoundTripTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = audit.check()
        cls.prior = retained.check()

    def test_pinned_dependency_and_scope(self):
        self.assertEqual(self.registry['root_provider_archive_sha256'], self.prior['archive_sha256'])
        self.assertEqual(self.registry['root_provider_registry_sha256'], self.prior['registry_sha256'])
        self.assertEqual(self.registry['source_context'], self.prior['source_context'])
        self.assertEqual(self.registry['native_l4'], [])
        self.assertEqual(self.registry['status'], 'authored_requires_rm_round_trip_audit')
        self.assertEqual(self.prior['theorem_count'], 15)

    def test_inventory(self):
        self.assertEqual(tuple(row['module'] for row in self.registry['modules']), audit.MODULES)
        names = [name for row in self.registry['modules'] for name in row['theorems']]
        self.assertEqual(len(names), 12)
        self.assertEqual(len(names), len(set(names)))
        self.assertIn('AxiomInfer.Provider.automatic_reverse_pair_sound', names)
        self.assertIn('AxiomInfer.Provider.rm_automatic_matched_run_inverse', names)

    def test_prior_bank_preserved(self):
        self.assertEqual(resume.make_plan()['wanted'], [])

    def test_source_digest_drift_rejected(self):
        target = pb.ROOT/'AxiomInferRoundTripProvider/Model.lean'
        original = Path.read_bytes
        def changed(path):
            return original(path)+(b'\n-- changed' if path == target else b'')
        with patch.object(Path, 'read_bytes', changed):
            with self.assertRaisesRegex(ValueError, 'RM round trip source registry differs'):
                audit.check()

    def test_failed_dependency_cannot_certify(self):
        with tempfile.TemporaryDirectory() as td, \
                patch.object(audit, 'check', return_value=self.registry), \
                patch.object(pb, 'verify_toolchain', return_value={}), \
                patch.object(audit.root_audit, 'audit', return_value={'status': 'incomplete'}):
            path = Path(td)/'audit'
            report = audit.audit(path)
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual(report['native_l4'], [])
            self.assertIn('RM root provider dependency audit failed', report['error'])
            self.assertEqual(report, pb.read(path/'rm-round-trip-audit.json'))

    def test_smoke_bound_to_registry(self):
        self.assertEqual(self.registry['smoke']['sha256'], pb.digest(pb.ROOT/audit.SMOKE))
        workflow = (pb.ROOT/'research/workflow-archive/rm-round-trip-audit.yml').read_text()
        self.assertIn('name: AxiomInfer RMHMC round trip audit', workflow)
        self.assertIn('workflow_dispatch:', workflow)
        self.assertNotIn('inputs:', workflow)
        self.assertIn('if: always()', workflow)
        self.assertIn('verification/rm-root-provider-audit-receipt.json', workflow)
        self.assertIn('verification/local/rm-round-trip/**/olean/**', workflow)


if __name__ == '__main__':
    unittest.main()

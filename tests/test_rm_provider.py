"""Fail-closed tests for retained HMC evidence and the RMHMC audit."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

from tools import audit_rm_provider as rp
from tools import proof_batch as pb
from tools import proof_batch_resume as resume
from tools import retain_provider_audit as retained


class RMProviderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = rp.check()

    def test_retained_provider_receipt(self):
        receipt = retained.check()
        self.assertEqual(receipt['theorem_count'], 13)
        self.assertEqual(receipt['dependency_count'], 5)
        self.assertEqual(receipt['native_l4'], [])

    def test_incomplete_or_forged_evidence(self):
        with tempfile.TemporaryDirectory() as td:
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as original:
                entries = {name: original.read(name) for name in original.namelist()}
            report_name = retained.PREFIX+'provider-audit.json'
            report = json.loads(entries[report_name])
            report['smoke']['returncode'] = 1
            entries[report_name] = json.dumps(report).encode()
            dest = Path(td)/'bad.zip'
            with zipfile.ZipFile(dest, 'w') as archive:
                for name, value in entries.items():
                    archive.writestr(name,value)
            with self.assertRaisesRegex(ValueError,'provider result failed'):
                retained.validate_archive(dest)

    def test_modified_log_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            dest = Path(td)/'bad.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as original, zipfile.ZipFile(dest, 'w') as archive:
                for name in original.namelist():
                    archive.writestr(name, original.read(name)+(b'changed' if name.endswith('/smoke.log') else b''))
            with self.assertRaisesRegex(ValueError,'provider log mismatch'):
                retained.validate_archive(dest)

    def test_source_registry_and_context(self):
        self.assertEqual(self.registry['source_context'],pb.context()[0])
        self.assertEqual(self.registry['native_l4'],[])
        self.assertEqual(len(resume.make_plan()['wanted']),0)
        self.assertEqual({r['module'] for r in self.registry['modules']},set(rp.MODULES))

    def test_source_drift(self):
        target = pb.ROOT/'AxIRMProvider/Metric.lean'
        original = Path.read_bytes
        def changed(path):
            return original(path)+(b'\n-- changed' if path==target else b'')
        with patch.object(Path,'read_bytes',changed):
            with self.assertRaisesRegex(ValueError,'RMHMC provider source registry differs'):
                rp.check()

    def test_base_audit_failure_cannot_certify(self):
        with tempfile.TemporaryDirectory() as td, patch.object(pb,'verify_toolchain',return_value={}), \
                patch.object(rp.ap,'audit',return_value={'status':'incomplete'}):
            path = Path(td)/'audit'
            report = rp.audit(path)
            self.assertEqual(report['status'],'incomplete')
            self.assertIn('base provider audit failed',report['error'])
            self.assertEqual(report,pb.read(path/'rm-provider-audit.json'))


if __name__ == '__main__':
    unittest.main()

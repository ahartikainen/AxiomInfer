"""Historical evidence and registry checks for the automatic RMHMC root path."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

from tools import audit_rm_root_provider as root_audit
from tools import proof_batch as pb
from tools import proof_batch_resume as resume
from tools import retain_rm_provider_audit as retained


class RMRootProviderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = root_audit.check()

    def test_retained_receipt(self):
        result = retained.check()
        self.assertEqual(result['theorem_count'], 20)
        self.assertEqual(result['base_provider_theorem_count'], 13)
        self.assertEqual(result['native_l4'], [])

    def modified_archive(self, name, mutate):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'modified.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                for member in src.namelist():
                    data = src.read(member)
                    dst.writestr(member, mutate(data) if member == name else data)
            with self.assertRaises(ValueError):
                retained.validate_archive(path)

    def test_failed_smoke_rejected(self):
        def fail(data):
            value = json.loads(data)
            value['smoke']['returncode'] = 1
            return json.dumps(value).encode()
        self.modified_archive(retained.PREFIX+'rm-provider-audit.json', fail)

    def test_tampered_log_rejected(self):
        self.modified_archive(retained.PREFIX+'axioms.log', lambda data: data+b'changed')

    def test_tampered_dependency_log_rejected(self):
        self.modified_archive(retained.PREFIX+'base-provider/proofs/axioms.log', lambda data: data+b'changed')

    def test_registry_and_prior_bank(self):
        self.assertEqual(self.registry['source_context'], pb.context()[0])
        self.assertEqual(self.registry['native_l4'], [])
        self.assertEqual(len(resume.make_plan()['wanted']), 0)
        self.assertEqual({r['module'] for r in self.registry['modules']}, set(root_audit.MODULES))

    def test_new_source_drift(self):
        target = pb.ROOT/'AxIRootProvider/Model.lean'
        original = Path.read_bytes
        def changed(path):
            return original(path)+(b'\n-- changed' if path==target else b'')
        with patch.object(Path,'read_bytes',changed):
            with self.assertRaisesRegex(ValueError,'RM root provider source registry differs'):
                root_audit.check()

    def test_failed_dependency_cannot_certify(self):
        with tempfile.TemporaryDirectory() as td, patch.object(pb,'verify_toolchain',return_value={}), \
                patch.object(root_audit.rp,'audit',return_value={'status':'incomplete'}):
            path = Path(td)/'audit'
            report = root_audit.audit(path)
            self.assertEqual(report['status'],'incomplete')
            self.assertIn('RM provider dependency audit failed',report['error'])
            self.assertEqual(report,pb.read(path/'rm-root-provider-audit.json'))


if __name__ == '__main__':
    unittest.main()

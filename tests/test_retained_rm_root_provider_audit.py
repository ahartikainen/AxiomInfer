"""Regression checks for the retained automatic-root audit."""
import json
from pathlib import Path
import tempfile
import unittest
import zipfile

from tools import proof_batch as pb
from tools import proof_batch_resume as resume
from tools import retain_rm_root_provider_audit as retained


class RetainedRMRootProviderTests(unittest.TestCase):
    def test_receipt(self):
        receipt = retained.check()
        self.assertEqual(receipt['theorem_count'], 15)
        self.assertEqual(receipt['rm_provider_theorem_count'], 20)
        self.assertEqual(receipt['base_provider_theorem_count'], 13)
        self.assertEqual(receipt['native_l4'], [])
        self.assertEqual(receipt['source_context'], pb.context()[0])
        self.assertEqual(resume.make_plan()['wanted'], [])

    def modified_archive(self, name, mutate):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'modified.zip'
            with zipfile.ZipFile(pb.ROOT/retained.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                self.assertIn(name, src.namelist())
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
        self.modified_archive(retained.PREFIX+'rm-root-provider-audit.json', fail)

    def test_wrong_commit_rejected(self):
        def wrong(data):
            value = json.loads(data)
            value['commit'] = '0'*40
            return json.dumps(value).encode()
        self.modified_archive(retained.PREFIX+'rm-root-provider-audit.json', wrong)

    def test_tampered_axiom_log_rejected(self):
        self.modified_archive(retained.PREFIX+'axioms.log', lambda data: data+b'changed')

    def test_tampered_nested_log_rejected(self):
        self.modified_archive(retained.PREFIX+'rm-provider/base-provider/proofs/axioms.log',
                              lambda data: data+b'changed')

    def test_tampered_module_log_rejected(self):
        self.modified_archive(retained.PREFIX+'logs/AxIRootProvider.Model.log',
                              lambda data: data+b'changed')

    def test_tampered_registry_rejected(self):
        self.modified_archive('rm-root-provider-contracts.json', lambda data: data+b' ')


if __name__ == '__main__':
    unittest.main()

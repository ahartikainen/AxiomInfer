"""Regression tests for the historical joint proof receipt."""
import json
from pathlib import Path
import tempfile
import unittest
import zipfile

from tools import retain_integrated_audit as r
from tools import proof_batch as pb


class RetainedIntegrationTests(unittest.TestCase):
    def test_receipt_replays(self):
        receipt = r.check()
        self.assertEqual(receipt['status'], 'joint_kernel_checked')
        self.assertEqual(receipt['module_count'], 277)
        self.assertEqual(receipt['theorem_count'], 277)
        self.assertEqual(receipt['source_context'], pb.context()[0])
        self.assertEqual(receipt['native_l4'], [])

    def corrupt(self, name, mutate, message):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)/'altered.zip'
            with zipfile.ZipFile(pb.ROOT/r.ARCHIVE) as src, zipfile.ZipFile(path, 'w') as dst:
                for member in src.namelist():
                    content = src.read(member)
                    if member == name:
                        content = mutate(content)
                    if content is not None:
                        dst.writestr(member, content)
            with self.assertRaisesRegex(ValueError, message):
                r.validate_archive(path)

    def mutate_report(self, fn, message):
        def mutate(data):
            record = json.loads(data)
            fn(record)
            return json.dumps(record).encode()
        self.corrupt(r.PREFIX+'integration.json', mutate, message)

    def test_partial_report_rejected(self):
        self.mutate_report(lambda x: x.update(full=False), 'complete joint audit')

    def test_missing_module_rejected(self):
        self.mutate_report(lambda x: x['modules'].pop(next(iter(x['modules']))), 'module results incomplete')

    def test_failed_module_rejected(self):
        self.mutate_report(lambda x: next(iter(x['modules'].values())).update(returncode=1), 'module did not pass')

    def test_changed_module_hash_rejected(self):
        self.mutate_report(lambda x: next(iter(x['modules'].values())).update(source_sha256='0'*64), 'module source mismatch')

    def test_native_promotion_rejected(self):
        self.mutate_report(lambda x: x.update(native_l4=['provider']), 'complete joint audit')

    def test_wrong_commit_rejected(self):
        self.mutate_report(lambda x: x.update(commit='0'*40), 'remote commit mismatch')

    def test_missing_log_rejected(self):
        self.corrupt(r.PREFIX+'logs/aad-bank-horner-append.log', lambda _: None, 'archive inventory differs')

    def test_corrupt_log_rejected(self):
        self.corrupt(r.PREFIX+'logs/aad-bank-horner-append.log', lambda x: x+b'changed', 'module log mismatch')

    def test_changed_axiom_log_rejected(self):
        self.corrupt(r.PREFIX+'axioms.log', lambda x: x+b'changed', 'axiom log digest mismatch')

    def test_registry_drift_rejected(self):
        self.corrupt('integrated-proofs.json', lambda x: x+b' ', 'registry bytes differ')

    def test_toolchain_drift_rejected(self):
        self.corrupt(r.PREFIX+'toolchain.json', lambda x: b'{}', 'toolchain mismatch')


if __name__ == '__main__':
    unittest.main()

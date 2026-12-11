"""Offline regression tests for cumulative banks and readable artifact identities."""
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch
import zipfile

from tools import proof_artifact_names as names
from tools import proof_bank as bank
from tools import proof_batch as pb
from tools import l4_coverage as coverage
from tools import verify_proof_artifact as verifier


class BankRegistryTests(unittest.TestCase):
    def test_existing_progress_survives_additive_bank(self):
        _, old, _ = pb.load_bank('research/proof-batches/round50-bank.json')
        _, new, _ = bank.check()
        for pid, row in old.items():
            self.assertEqual(row['fingerprint'], new[pid]['fingerprint'])
        old_plan = pb.make_plan()
        new_plan = pb.make_plan(bank.MASTER.as_posix())
        self.assertEqual(old_plan['context'], new_plan['context'])
        self.assertEqual(old_plan['prior'], {k: v for k, v in new_plan['prior'].items() if k in old})
        self.assertTrue(set(old_plan['wanted']).issubset(new_plan['wanted']))

    def test_duplicate_bank_path_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pb.write(root/bank.INDEX, {'schema_version': 1, 'banks': ['research/proof-batches/x.json']*2})
            pb.write(root/'research/proof-batches/x.json', {'schema_version': 1, 'problems': []})
            with self.assertRaisesRegex(ValueError, 'duplicate bank'):
                bank.assemble(root)

    def test_duplicate_problem_id_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = ['research/proof-batches/x.json', 'research/proof-batches/y.json']
            pb.write(root/bank.INDEX, {'schema_version': 1, 'banks': paths})
            for path in paths:
                pb.write(root/path, {'schema_version': 1, 'problems': [{'id': 'x'}]})
            with self.assertRaisesRegex(ValueError, 'duplicate problem'):
                bank.assemble(root)

    def test_stale_master_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = 'research/proof-batches/x.json'
            pb.write(root/bank.INDEX, {'schema_version': 1, 'banks': [path]})
            pb.write(root/path, {'schema_version': 1, 'problems': []})
            pb.write(root/bank.MASTER, {'problems': []})
            with self.assertRaisesRegex(ValueError, 'stale'):
                bank.check(root)

    def test_coverage_includes_every_current_scope_and_obligation(self):
        report = coverage.inspect()
        levels = pb.read(pb.ROOT/'verification/levels.json')
        obligations = pb.read(pb.ROOT/'verification/obligations.json')
        self.assertEqual(report['scope_count'], len(levels['components']))
        self.assertEqual(report['obligation_count'], len(obligations['obligations']))
        self.assertEqual(report['open_gate_count'], len(levels['components'])*len(coverage.REQUIRED_GATES))
        self.assertEqual(report['native_l4_count'], 0)
        self.assertEqual(sum(len(g['candidate_ids']) for g in report['groups'].values()), report['bank_count'])

    def test_unregistered_scope_fails_closed(self):
        original = pb.read
        def changed(path):
            data = original(path)
            if path.name == 'levels.json':
                data['components'].append(dict(data['components'][0], id='unregistered-scope'))
            return data
        with patch.object(pb, 'read', side_effect=changed):
            with self.assertRaisesRegex(ValueError, 'every current component'):
                coverage.inspect()

    def test_fake_native_promotion_rejected(self):
        original = pb.read
        def changed(path):
            data = original(path)
            if path.name == coverage.REGISTRY.name:
                data['components'][0]['gate_status']['native-refinement'] = 'proved'
            return data
        with patch.object(pb, 'read', side_effect=changed):
            with self.assertRaisesRegex(ValueError, 'native evidence verification'):
                coverage.inspect()


class ArtifactNameTests(unittest.TestCase):
    def test_compatible_safe_name(self):
        self.assertEqual(names.artifact_prefix('Fix: L4 / proof bank', 'a'*40, 100, 1),
                         'AxiomInfer-proof-batch-fix-l4-proof-bank--aaaaaaaaaaaa--100-1')
        self.assertEqual(names.artifact_label('Ää: @#!', 'b'*40), 'AxiomInfer-proof-batch-aa--bbbbbbbbbbbb')
        self.assertEqual(names.artifact_label('🚀', 'b'*40), 'AxiomInfer-proof-batch-commit--bbbbbbbbbbbb')
        self.assertEqual(names.artifact_label('A'*100, 'b'*40), 'AxiomInfer-proof-batch-'+'a'*64+'--bbbbbbbbbbbb')
        with self.assertRaises(ValueError):
            names.artifact_prefix('bad', 'b'*12, 100, 1)

    def test_commit_and_attempt_identity(self):
        prefix = names.checkout_prefix(100, 1)
        self.assertEqual(names.require_checkout_prefix(prefix, 100, 1), prefix)
        for run, attempt in [(101, 1), (100, 2)]:
            with self.assertRaisesRegex(ValueError, 'checked-out'):
                names.require_checkout_prefix(prefix, run, attempt)
        with self.assertRaisesRegex(ValueError, 'checked-out'):
            names.require_checkout_prefix(prefix.replace('AxiomInfer', 'AxiomAD'), 100, 1)

    def test_named_published_bundle_and_plan_commit(self):
        prefix = names.checkout_prefix(123, 1)
        commit = pb.git(pb.ROOT, 'rev-parse', 'HEAD')
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            evidence = root/'combined'
            for name in ('combined-summary.json', 'next-progress.json', 'next-selection.json'):
                pb.write(evidence/name, {})
            pb.write(evidence/'plan.json', {'commit': commit})
            archive = root/'published.zip'
            with zipfile.ZipFile(archive, 'w') as z:
                for file in evidence.iterdir():
                    z.write(file, file.name)
            digest = verifier.file_sha256(archive)
            metadata = {'id': 42, 'name': prefix+'-combined', 'expired': False,
                        'workflow_run': {'id': 123}, 'digest': 'sha256:'+digest,
                        'size_in_bytes': archive.stat().st_size}
            with patch.object(verifier, 'gh_metadata', return_value=metadata), \
                 patch.object(verifier, 'gh_download', side_effect=lambda r, a, p: shutil.copyfile(archive, p)):
                receipt = verifier.verify_published('owner/repo', 123, 1, 42, digest, evidence, prefix)
                self.assertEqual(receipt['name'], prefix+'-combined')
                self.assertEqual(receipt['files'], 4)
                pb.write(evidence/'plan.json', {'commit': '0'*40})
                with self.assertRaisesRegex(ValueError, 'plan commit'):
                    verifier.verify_published('owner/repo', 123, 1, 42, digest, evidence, prefix)


if __name__ == '__main__':
    unittest.main()

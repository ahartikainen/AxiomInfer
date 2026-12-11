"""Fail-closed cleanup of exact current-attempt intermediate artifacts."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from zipfile import ZipFile

from tools import finalize_proof_artifact as f


class CleanupTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.combined = self.root/'combined'
        self.combined.mkdir()
        self.ledger = self.root/'cleanup.json'
        self.prefix = 'AxiomInfer-proof-batch-commit--0123456789ab--123-2'
        self.plan = {'commit': '0123456789ab' + '0'*28, 'plan_id': 'example',
                     'shards': [{'id': 0}, {'id': 1}]}
        self.collection = {'commit': self.plan['commit'], 'plan_id': 'example',
                           'expected_shards': [0, 1], 'collected_shards': [0, 1],
                           'collection_status': 'complete', 'all_shards_collected': True,
                           'missing_shards': [], 'unusable_shards': [], 'invalid_shards': [],
                           'proof_batch_status': 'incomplete', 'counts': {'unresolved': 2}}
        (self.combined/'plan.json').write_text(json.dumps(self.plan))
        self.save_collection()
        self.rows = []
        self.archives = {}
        for idx in (0, 1):
            directory = self.combined/'shards'/f'shard-{idx}'
            directory.mkdir(parents=True)
            result = directory/'failure.log'
            result.write_text(f'Failed Lean proof {idx}\n')
            archive = self.root/f'shard-{idx}.zip'
            with ZipFile(archive, 'w') as z:
                z.write(result, result.name)
            aid = 100+idx
            self.archives[aid] = archive
            self.rows.append({'id': aid, 'name': f'{self.prefix}-s{idx}', 'expired': False,
                              'workflow_run': {'id': 123, 'head_sha': self.plan['commit']},
                              'size_in_bytes': archive.stat().st_size,
                              'digest': 'sha256:'+f.va.file_sha256(archive)})
        # The plan is exactly a two-file projection of the combined ZIP.
        (self.combined/'l4-coverage-summary.json').write_text('{}\n')
        self.save_plan_archive()
        # Other attempts, unrelated artifacts and the replacement are excluded.
        self.rows += [{'id': 42, 'name': self.prefix+'-combined'},
                      {'id': 43, 'name': self.prefix.replace('--123-2', '--123-1')+'-s0'},
                      {'id': 44, 'name': self.prefix+'-s999'}]
        self.verify = self.start(f.va, 'verify_published', return_value={'status': 'verified'})
        self.start(f.names, 'require_checkout_prefix', return_value=self.prefix)
        self.list = self.start(f, 'list_artifacts', side_effect=lambda *a: self.rows)
        self.meta = self.start(f.va, 'gh_metadata', side_effect=lambda r, aid: next(x for x in self.rows if x['id'] == aid))
        self.download = self.start(f.va, 'gh_download', side_effect=lambda r, aid, p: p.write_bytes(self.archives[aid].read_bytes()))
        self.delete = self.start(f, 'delete_artifact')

    def save_plan_archive(self):
        archive = self.root/'plan.zip'
        with ZipFile(archive, 'w') as z:
            for name in ('plan.json', 'l4-coverage-summary.json'):
                z.write(self.combined/name, name)
        self.archives[41] = archive
        self.rows = [row for row in self.rows if row['id'] != 41]
        self.rows.append({'id': 41, 'name': self.prefix+'-plan', 'expired': False,
                          'workflow_run': {'id': 123, 'head_sha': self.plan['commit']},
                          'size_in_bytes': archive.stat().st_size,
                          'digest': 'sha256:'+f.va.file_sha256(archive)})

    def start(self, obj, name, **kwargs):
        p = patch.object(obj, name, **kwargs)
        self.addCleanup(p.stop)
        return p.start()

    def save_collection(self):
        (self.combined/'collection.json').write_text(json.dumps(self.collection))

    def finalize(self, enabled=True):
        return f.finalize('owner/repo', 123, 2, 42, '0'*64, self.combined, self.prefix,
                          cleanup_shards=enabled, ledger=self.ledger)

    def test_complete_failed_proofs_pruned_exact_ids(self):
        result = self.finalize()
        self.assertEqual(result['status'], 'deleted')
        self.assertEqual(result['deleted'], [100, 101, 41])
        self.assertEqual(result['verified_plan']['artifact_id'], 41)
        self.assertEqual(result['verified_plan']['files'], 2)
        self.assertEqual([x.args for x in self.delete.call_args_list], [('owner/repo', 100), ('owner/repo', 101), ('owner/repo', 41)])
        self.assertEqual(result, json.loads(self.ledger.read_text()))
        self.verify.assert_called_once()

    def test_partial_kept(self):
        self.collection.update(collection_status='partial', all_shards_collected=False,
                               collected_shards=[0], missing_shards=[1])
        self.save_collection()
        self.assertEqual(self.finalize()['status'], 'kept')
        self.list.assert_not_called()
        self.delete.assert_not_called()

    def test_invalid_or_unusable_kept(self):
        self.collection.update(collection_status='invalid_evidence', invalid_shards=[1])
        self.save_collection()
        self.assertEqual(self.finalize()['status'], 'kept')
        self.delete.assert_not_called()

    def test_disabled_kept_after_verify(self):
        self.assertEqual(self.finalize(False)['reason'], 'cleanup_disabled')
        self.verify.assert_called_once()
        self.list.assert_not_called()
        self.delete.assert_not_called()

    def test_combined_verification_failure_never_deletes(self):
        self.verify.side_effect = ValueError('bad combined digest')
        with self.assertRaisesRegex(ValueError, 'bad combined digest'):
            self.finalize()
        self.delete.assert_not_called()
        self.assertEqual(json.loads(self.ledger.read_text())['status'], 'failed')

    def test_missing_or_duplicate_ids_fail_closed(self):
        original = list(self.rows)
        for rows in ([r for r in original if r['id'] != 101], original+[dict(original[0], id=999)],
                     [dict(r, id=100) if r['id'] == 101 else r for r in original]):
            with self.subTest(rows=rows):
                self.rows = rows
                with self.assertRaises(ValueError):
                    self.finalize()
                self.delete.assert_not_called()

    def test_last_shard_mismatch_prevents_all_deletion(self):
        (self.combined/'shards/shard-1/failure.log').write_text('different result!')
        with self.assertRaisesRegex(ValueError, 'size mismatch|hash mismatch'):
            self.finalize()
        self.assertEqual(self.download.call_count, 2)
        self.delete.assert_not_called()

    def test_wrong_commit_or_expiration_prevents_all_deletion(self):
        self.rows[1]['workflow_run']['head_sha'] = 'another commit'
        with self.assertRaisesRegex(ValueError, 'identity mismatch'):
            self.finalize()
        self.delete.assert_not_called()

    def test_delete_error_receipt_preserves_completed_ids(self):
        self.delete.side_effect = [None, subprocess.CalledProcessError(1, ['gh'])]
        with self.assertRaises(subprocess.CalledProcessError):
            self.finalize()
        receipt = json.loads(self.ledger.read_text())
        self.assertEqual(receipt['status'], 'failed')
        self.assertEqual(receipt['deleted'], [100])
        self.assertEqual(receipt['deleting'], 101)

    def test_empty_plan_prunes_only_plan(self):
        self.plan['shards'] = []
        (self.combined/'plan.json').write_text(json.dumps(self.plan))
        self.collection.update(expected_shards=[], collected_shards=[])
        self.save_collection()
        self.save_plan_archive()
        self.assertEqual(self.finalize()['deleted'], [41])
        self.delete.assert_called_once_with('owner/repo', 41)

    def test_plan_mismatch_prevents_all_deletion(self):
        (self.combined/'l4-coverage-summary.json').write_text('{"changed":true}')
        with self.assertRaisesRegex(ValueError, 'size mismatch|hash mismatch'):
            self.finalize()
        self.delete.assert_not_called()

    def test_missing_plan_prevents_all_deletion(self):
        self.rows = [r for r in self.rows if r['id'] != 41]
        with self.assertRaisesRegex(ValueError, 'missing expected intermediate'):
            self.finalize()
        self.delete.assert_not_called()

    def test_extra_plan_member_prevents_all_deletion(self):
        archive = self.archives[41]
        with ZipFile(archive, 'a') as z:
            z.writestr('extra.json', '{}')
        row = next(r for r in self.rows if r['id'] == 41)
        row.update(size_in_bytes=archive.stat().st_size, digest='sha256:'+f.va.file_sha256(archive))
        with self.assertRaisesRegex(ValueError, 'file list differs'):
            self.finalize()
        self.delete.assert_not_called()


if __name__ == '__main__':
    unittest.main()

"""Offline regression tests for GitHub artifact propagation and integrity."""
import subprocess
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

from tools import verify_proof_artifact as va


class PublishedArtifactTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.directory = self.root/'combined'
        self.directory.mkdir()
        for name in ('combined-summary.json', 'plan.json', 'next-progress.json', 'next-selection.json'):
            (self.directory/name).write_text('{}\n')
        (self.directory/'shards').mkdir()
        (self.directory/'shards'/'result.log').write_text('Lean result\n')
        self.archive = self.root/'published.zip'
        with zipfile.ZipFile(self.archive, 'w') as archive:
            for path in self.directory.rglob('*'):
                if path.is_file():
                    archive.write(path, path.relative_to(self.directory).as_posix())
        self.digest = va.file_sha256(self.archive)
        self.metadata = {'id': 42, 'name': 'axiominfer-proof-batch-123-1-combined',
                         'expired': False, 'workflow_run': {'id': 123},
                         'digest': 'sha256:'+self.digest, 'size_in_bytes': self.archive.stat().st_size}

    def verify(self):
        return va.verify_published('owner/repo', 123, 1, 42, self.digest, self.directory)

    def test_delayed_visibility_and_partial_download(self):
        error = subprocess.CalledProcessError(1, ['gh', 'api'])
        calls = []
        def gh_run(argv, **kwargs):
            calls.append(argv[-1])
            if argv[-1].endswith('/zip'):
                if calls.count(argv[-1]) < 3:
                    kwargs['stdout'].write(b'partial')
                    raise error
                kwargs['stdout'].write(self.archive.read_bytes())
                return subprocess.CompletedProcess(argv, 0)
            if calls.count(argv[-1]) == 1:
                raise error
            import json
            return subprocess.CompletedProcess(argv, 0, stdout=json.dumps(self.metadata).encode())
        with patch.object(va.subprocess, 'run', side_effect=gh_run), patch.object(va.time, 'sleep') as sleep:
            result = self.verify()
        self.assertEqual(result['files'], 5)
        self.assertEqual([call.args[0] for call in sleep.call_args_list], [1, 1, 2])
        self.assertEqual(len(calls), 5)

    def test_exhausted_visibility_retry_fails(self):
        with patch.object(va, 'gh_metadata', side_effect=subprocess.CalledProcessError(1, ['gh'])) as metadata, \
             patch.object(va, 'gh_download') as download, patch.object(va.time, 'sleep') as sleep:
            with self.assertRaises(subprocess.CalledProcessError):
                self.verify()
        self.assertEqual(metadata.call_count, len(va.PUBLISHED_READ_BACKOFF)+1)
        self.assertEqual(sleep.call_count, len(va.PUBLISHED_READ_BACKOFF))
        download.assert_not_called()

    def test_exhausted_download_retry_fails(self):
        with patch.object(va, 'gh_metadata', return_value=self.metadata), \
             patch.object(va, 'gh_download', side_effect=subprocess.TimeoutExpired(['gh'], 90)) as download, \
             patch.object(va.time, 'sleep') as sleep:
            with self.assertRaises(subprocess.TimeoutExpired):
                self.verify()
        self.assertEqual(download.call_count, len(va.PUBLISHED_READ_BACKOFF)+1)
        self.assertEqual(sleep.call_count, len(va.PUBLISHED_READ_BACKOFF))

    def test_identity_mismatch_fails_without_retry(self):
        with patch.object(va, 'gh_metadata', return_value=dict(self.metadata, name='other')) as metadata, \
             patch.object(va, 'gh_download') as download, patch.object(va.time, 'sleep') as sleep:
            with self.assertRaisesRegex(ValueError, 'identity mismatch'):
                self.verify()
        metadata.assert_called_once()
        download.assert_not_called()
        sleep.assert_not_called()

    def test_digest_mismatch_fails_without_retry(self):
        with patch.object(va, 'gh_metadata', return_value=self.metadata), \
             patch.object(va, 'gh_download', side_effect=lambda r, a, p: p.write_bytes(b'wrong')) as download, \
             patch.object(va.time, 'sleep') as sleep:
            with self.assertRaisesRegex(ValueError, 'size or SHA-256 mismatch'):
                self.verify()
        download.assert_called_once()
        sleep.assert_not_called()

    def test_zip_content_mismatch_fails_without_retry(self):
        (self.directory/'shards'/'result.log').write_text('wrong proof\n')
        with patch.object(va, 'gh_metadata', return_value=self.metadata), \
             patch.object(va, 'gh_download', side_effect=lambda r, a, p: p.write_bytes(self.archive.read_bytes())), \
             patch.object(va.time, 'sleep') as sleep:
            with self.assertRaisesRegex(ValueError, 'file hash mismatch'):
                self.verify()
        sleep.assert_not_called()


if __name__ == '__main__':
    unittest.main()

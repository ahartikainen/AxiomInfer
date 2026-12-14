"""Synthetic transport tests: no network or destructive GitHub API calls."""
import contextlib
import io
import shutil
import tempfile
import unittest
import zipfile
from pathlib import Path

from tools import manage_development_artifacts as manager
from tools import hosted_pre_rust as hosted


class FakeAPI:
    def __init__(self, directory):
        self.directory = directory
        self.rows = {}
        self.deleted = []

    def list(self):
        return list(self.rows.values())

    def add(self, name, files):
        aid = len(self.rows) + len(self.deleted) + 1
        path = self.directory / f'{aid}.zip'
        with zipfile.ZipFile(path, 'w') as archive:
            for k, v in files.items():
                archive.writestr(k, v)
        self.rows[aid] = {'id': aid, 'name': name, 'expired': False,
                          'digest': 'sha256:' + hosted.digest(path)}
        return aid

    def download(self, aid, path):
        shutil.copyfile(self.directory / f'{aid}.zip', path)

    def delete(self, aid):
        self.deleted.append(aid)
        del self.rows[aid]


class ArtifactManagementTests(unittest.TestCase):
    current = {'commit': 'abc', 'run_id': '123', 'attempt': 1}

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.api = FakeAPI(self.root)
        self.bundle = self.root / 'bundle'
        self.journal = self.root / 'journal.json'
        self.capture = contextlib.redirect_stdout(io.StringIO())
        self.capture.__enter__()
        self.addCleanup(self.capture.__exit__, None, None, None)

    def raw(self, *, omit=None):
        ids = []
        for suite in hosted.SUITES:
            if suite != omit:
                ids.append(self.api.add(f'AxiomInfer-pre-rust-123-{suite}', {'report.json': suite}))
        ids.append(self.api.add('AxiomInfer-rm-gaussian-provider-audit-abc-123-1', {'provider.log': 'p'}))
        ids.append(self.api.add('AxiomInfer-regression-123-1', {'regression.log': 'r'}))
        return ids

    def assemble(self, bundle=None, current=None):
        bundle = bundle or self.bundle
        current = current or self.current
        (bundle / 'pre-rust-summary').mkdir(exist_ok=True)
        (bundle / 'pre-rust-summary/summary.json').write_text('{}')
        files = manager.inventory(bundle)
        hosted.write(bundle / 'bundle.json', {'schema_version': 1, 'identity': current,
                     'status': 'incomplete', 'native_l4': 0, 'ready_for_full_rust': False, 'files': files})
        (bundle / 'README.md').write_text('Synthetic incomplete audit')
        return self.api.add(manager.combined_name(current), {
            p.relative_to(bundle).as_posix(): p.read_bytes() for p in bundle.rglob('*') if p.is_file()})

    def test_incomplete_audit_can_retire_inputs_after_round_trip(self):
        raw = self.raw()
        unrelated = self.api.add('other-artifact', {'other.txt': 'keep'})
        manager.prepare(self.api, self.bundle, self.journal, self.current)
        final = self.assemble()
        removed = manager.cleanup(self.api, self.bundle, self.journal, self.current, final)
        self.assertEqual(set(removed), set(raw))
        self.assertEqual(set(self.api.rows), {unrelated, final})
        self.assertTrue(self.api.rows[final]['name'].startswith('zip-'))

    def test_missing_receipt_preserves_all_inputs(self):
        self.raw(omit='VIRun')
        manager.prepare(self.api, self.bundle, self.journal, self.current)
        final = self.assemble()
        self.assertEqual(manager.cleanup(self.api, self.bundle, self.journal, self.current, final), [])
        self.assertEqual(self.api.deleted, [])

    def test_corrupted_uploaded_archive_never_deletes(self):
        self.raw()
        manager.prepare(self.api, self.bundle, self.journal, self.current)
        final = self.assemble()
        archive = self.root / f'{final}.zip'
        with zipfile.ZipFile(archive, 'a') as z:
            z.writestr('unexpected.txt', 'bad')
        self.api.rows[final]['digest'] = 'sha256:' + hosted.digest(archive)
        with self.assertRaises(ValueError):
            manager.cleanup(self.api, self.bundle, self.journal, self.current, final)
        self.assertFalse(self.api.deleted)

    def test_previous_combined_receipts_support_selective_retry(self):
        self.raw()
        manager.prepare(self.api, self.bundle, self.journal, self.current)
        first = self.assemble()
        manager.cleanup(self.api, self.bundle, self.journal, self.current, first)
        retry = {**self.current, 'attempt': 2}
        replacement = self.api.add('AxiomInfer-pre-rust-123-VIRun', {'report.json': 'retry'})
        second = self.root / 'bundle-retry'
        journal = self.root / 'journal-retry.json'
        manager.prepare(self.api, second, journal, retry)
        self.assertEqual((second / 'pre-rust-receipts/AxiomInfer-pre-rust-123-VIRun/report.json').read_text(), 'retry')
        self.assertEqual((second / 'pre-rust-receipts/AxiomInfer-pre-rust-123-Adaptive/report.json').read_text(), 'Adaptive')
        self.assertTrue((second / 'history' / (manager.combined_name(self.current) + '.zip')).is_file())
        final = self.assemble(second, retry)
        removed = manager.cleanup(self.api, second, journal, retry, final)
        self.assertEqual(set(removed), {first, replacement})
        self.assertEqual(list(self.api.rows), [final])

    def test_unsafe_zip_and_unrelated_runs_rejected(self):
        aid = self.api.add('AxiomInfer-pre-rust-123-VIRun', {'../escape': 'bad'})
        with self.assertRaises(ValueError):
            manager.prepare(self.api, self.bundle, self.journal, self.current)
        self.assertIn(aid, self.api.rows)
        self.assertIsNone(manager.classify('AxiomInfer-pre-rust-999-VIRun', self.current))
        self.assertIsNone(manager.classify('AxiomInfer-rm-gaussian-provider-audit-other-123-1', self.current))


if __name__ == '__main__':
    unittest.main()

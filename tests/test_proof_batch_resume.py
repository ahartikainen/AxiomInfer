"""Offline checks for the current pointer and versioned, audited retry state."""
import copy
from pathlib import Path
import shutil
import subprocess
import unittest
from unittest.mock import patch
from zipfile import ZipFile

import test_proof_batch as fixtures
from tools import proof_batch as pb
from tools import proof_batch_resume as resume


class ResumeTests(unittest.TestCase):
    def setUp(self):
        f = fixtures.ProofBatchTests()
        f.setUp()
        self.addCleanup(f.doCleanups)
        self.f = f
        self.root = f.root
        self.manifest = resume.MASTER
        pb.write(self.root/self.manifest, f.bank)
        initial = f.plan()
        pb.write(self.root/resume.LEGACY, {'schema_version': 1, 'proved': {
            p: f.record(initial, p) for p in ('a', 'c')}})
        (self.root/resume.CURRENT).write_text(self.manifest+'\n')

    def prepare(self, **kw):
        return resume.prepare(root=self.root, **kw)

    def plan(self, **kw):
        return resume.make_plan(root=self.root, **kw)

    def test_versioned_pointer_keeps_exact_selection(self):
        old = self.plan()
        desc = self.prepare()
        new = self.plan()
        self.assertEqual(old['context'], new['context'])
        self.assertEqual(old['prior'], new['prior'])
        self.assertEqual(new['selected'], ['a', 'b'])
        self.assertEqual(desc['unresolved_targets'], ['b'])
        self.assertEqual(desc['replay_prerequisites'], ['a'])
        self.assertEqual(desc['skipped'], ['c'])
        self.assertEqual(resume.pointer(self.root), 'research/proof-batches/l4-bank-next-01.json')
        self.assertEqual(pb.read(self.root/desc['state_path']), pb.read(self.root/resume.LEGACY))
        self.assertEqual(self.plan(only='c')['selected'], [])
        self.assertEqual(self.plan(force=True)['selected'], ['a', 'b', 'c'])
        pb.verify_plan(new, self.root)

    def test_new_version_preserves_old_files(self):
        first = self.prepare()
        path = self.root/resume.pointer(self.root)
        old_digest = pb.digest(path)
        second = self.prepare()
        self.assertNotEqual(first['state_path'], second['state_path'])
        self.assertEqual(pb.digest(path), old_digest)
        self.assertEqual(resume.pointer(self.root), 'research/proof-batches/l4-bank-next-02.json')
        with self.assertRaisesRegex(ValueError, 'new distinct'):
            self.prepare(state=first['state_path'])

    def test_tampered_state_rejected(self):
        desc = self.prepare()
        pb.write(self.root/desc['state_path'], {'schema_version': 1, 'proved': {}})
        with self.assertRaisesRegex(ValueError, 'progress digest'):
            self.plan()

    def test_stale_bank_requires_regeneration(self):
        self.prepare()
        bank = pb.read(self.root/self.manifest)
        p = copy.deepcopy(bank['problems'][-1])
        p.update(id='d', module='Batch.d', theorems=['target_d'], template='d.lean.in')
        self.f.put('d.lean.in', 'theorem target_d : True := by\n  {{PROOF}}\n')
        bank['problems'].append(p)
        pb.write(self.root/self.manifest, bank)
        with self.assertRaisesRegex(ValueError, 'stale'):
            self.plan()
        desc = self.prepare()
        self.assertEqual(desc['previously_proved'], 2)
        self.assertEqual(desc['unresolved_targets'], ['b', 'd'])

    def test_context_drift_requires_regeneration(self):
        self.prepare()
        self.f.put('AxiomInfer.lean', 'changed\n')
        with self.assertRaisesRegex(ValueError, 'stale'):
            self.plan()
        self.assertEqual(self.prepare()['previously_proved'], 0)

    def test_override_not_allowed_for_current_retry(self):
        self.prepare()
        with self.assertRaisesRegex(ValueError, 'already pins'):
            self.plan(progress=resume.LEGACY)
        self.assertEqual(self.plan(manifest=self.manifest, progress=resume.LEGACY)['selected'], ['a','b'])

    def test_old_evidence_cannot_replace_current_valid_record(self):
        self.prepare()
        old = pb.read(self.root/resume.LEGACY)['proved']['a']
        stale = dict(old, context='0'*64)
        with patch.object(resume, 'import_evidence', return_value=({'a': stale}, {})):
            self.assertEqual(self.prepare(evidence=['old.zip'])['previously_proved'], 2)

    def make_archive(self, tamper=False):
        # Archive the exact checked-out sources. Replay happens in a detached
        # historical worktree, independently of the current pointer.
        self.prepare()
        subprocess.run(['git', 'add', '.'], cwd=self.root, check=True)
        subprocess.run(['git', '-c', 'user.name=Test', '-c', 'user.email=test@example.com',
                        'commit', '-qm', 'batch inputs'], cwd=self.root, check=True)
        plan = self.plan()
        for shard in plan['shards']:
            self.f.fake_shard(plan, shard)
        output = self.root/'combined'
        pb.collect(plan, self.root/'artifacts', output, self.root)
        shutil.copytree(self.root/'artifacts', output/'shards')
        if tamper:
            pb.write(output/'next-progress.json', {'schema_version': 1, 'proved': {}})
        archive = self.root/'evidence.zip'
        with ZipFile(archive, 'w') as z:
            for path in output.rglob('*'):
                if path.is_file():
                    z.write(path, path.relative_to(output).as_posix())
        return archive

    def test_import_verified_archive_and_finish_batch(self):
        archive = self.make_archive()
        result = self.prepare(evidence=[archive])
        self.assertEqual(result['previously_proved'], 3)
        self.assertEqual(result['scheduled'], 0)
        self.assertEqual(self.plan()['selected'], [])
        self.assertTrue((self.root/'research/proof-batches/l4-bank-attempt-history-02.json').is_file())

    def test_import_rejects_tampered_ledger(self):
        archive = self.make_archive(tamper=True)
        with self.assertRaisesRegex(ValueError, 'archived collection mismatch'):
            self.prepare(evidence=[archive])
        self.assertTrue(resume.pointer(self.root).endswith('next-01.json'))

    def test_unsafe_zip_member_rejected(self):
        archive = self.root/'bad.zip'
        with ZipFile(archive, 'w') as z:
            z.writestr('../outside', 'bad')
        with self.assertRaisesRegex(ValueError, 'unsafe'):
            resume.unpack(archive, self.root/'unpacked')


if __name__ == '__main__':
    unittest.main()

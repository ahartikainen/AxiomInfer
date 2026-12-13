import tempfile
import unittest
from pathlib import Path

from tools import audit_pre_rust as pre
from tools import replay_pre_rust_shards as replay


class ShardTests(unittest.TestCase):
    def test_exact_registered_pending_shards(self):
        reg=pre.check()
        seen=set()
        for group in replay.PENDING:
            row=reg['groups'][group];text=(pre.ROOT/row['path']).read_text()
            parts=list(replay.shards(text,3))
            guards=[s for _,t in parts for s in t.splitlines() if s.startswith('#guard ')]
            self.assertEqual(guards,[s for s in text.splitlines() if s.startswith('#guard ')])
            ids=[i for ss,_ in parts for i in ss]
            self.assertEqual(len(ids),row['case_count']);self.assertFalse(seen.intersection(ids));seen.update(ids)
        self.assertEqual(len(seen),91)

    def test_unregistered_or_duplicate_guard_rejected(self):
        for text in ['#guard true\n','-- abc-001: a\n#guard true\n-- abc-001: b\n#guard true\n',
                     '-- abc-001: missing\ndef x := 1\n']:
            with self.assertRaises(ValueError): list(replay.shards(text,1))

    def test_cached_artifact_mutation_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'a';p.write_text('ok')
            row={'returncode':0,'source_sha256':'test','log_sha256':replay.digest(p)}
            self.assertTrue(replay.cached_pass(row,{'source_sha256':'test'},{'log_sha256':p}))
            p.write_text('altered')
            with self.assertRaises(ValueError): replay.cached_pass(row,{'source_sha256':'test'},{'log_sha256':p})
            self.assertFalse(replay.cached_pass({'returncode':124},{},{}))


if __name__=='__main__': unittest.main()

"""Offline tests of the proof-bank planner and fail-closed collector."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from tools import proof_batch as pb
from tools import collect_proof_batch as collector


class ProofBatchTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        for path in ('AxiomInfer.lean', 'lean-toolchain', 'lakefile.lean',
                     'tools/proof_batch.py', 'tools/audit_proofs.py'):
            self.put(path, 'fixture\n')
        pb.write(self.root/'lake-manifest.json', {'packages': [], 'packagesDir': '.lake/packages'})
        subprocess.run(['git', 'init', '-q', str(self.root)], check=True)
        subprocess.run(['git', '-C', str(self.root), '-c', 'user.name=Test',
                        '-c', 'user.email=test@example.com', 'commit', '-q',
                        '--allow-empty', '-m', 'fixture'], check=True)
        self.bank = {'schema_version': 1, 'batch_id': 'test', 'problems': []}
        for name, deps in [('a', []), ('b', ['a']), ('c', [])]:
            template = f'{name}.lean.in'
            self.put(template, ''.join(f'import Batch.{d}\n' for d in deps) +
                     f'theorem target_{name} : True := by\n  {{{{PROOF}}}}\n')
            self.bank['problems'].append({'id': name, 'module': f'Batch.{name}',
                'theorems': [f'target_{name}'], 'template': template, 'depends_on': deps,
                'timeout_seconds': 10, 'candidates': [{'id': 'first', 'proofs': {'PROOF': 'trivial'}}]})
        self.save_bank()
        self.save_progress({})

    def put(self, rel, text):
        path = self.root/rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding='utf-8')

    def save_bank(self):
        pb.write(self.root/'bank.json', self.bank)

    def save_progress(self, proved):
        pb.write(self.root/'progress.json', {'schema_version': 1, 'proved': proved})

    def plan(self, only='', force=False, shards=16):
        return pb.make_plan('bank.json', 'progress.json', only, shards, force, self.root)

    def record(self, plan, name):
        _, problems, _ = pb.load_bank('bank.json', self.root)
        p = problems[name]
        return {'status': 'proved', 'context': plan['context'], 'fingerprint': p['fingerprint'],
                'candidate': 'first', 'source_sha256': p['rendered']['first']['sha256'],
                'log_sha256': pb.sha(f"'target_{name}' does not depend on any axioms\n".encode()),
                'axioms': {f'target_{name}': []}}

    def fake_shard(self, plan, shard, failures=()):
        out = self.root/'artifacts'/f"shard-{shard['id']}"
        pb.write(out/'toolchain.json', {'lean_revision': pb.LEAN_REV, 'packages': {}})
        _, problems, _ = pb.load_bank('bank.json', self.root)
        results = {}
        for name in shard['problems']:
            if name in failures:
                results[name] = {'status': 'unresolved'}
                continue
            rec = self.record(plan, name)
            results[name] = rec
            pd = out/'problems'/name
            ad = pd/'first'
            ad.mkdir(parents=True)
            source = problems[name]['rendered']['first']['source']
            for file in (ad/'candidate.lean', pd/'solution.lean'):
                file.write_text(source, encoding='utf-8')
            (ad/'audited.lean').write_text(source + f'\n#print axioms target_{name}\n', encoding='utf-8')
            (ad/'lean.log').write_text(f"'target_{name}' does not depend on any axioms\n", encoding='utf-8')
            pb.write(ad/'attempt.json', dict(rec, returncode=0, timeout=False))
        summary = {'plan_id': plan['plan_id'], 'commit': plan['commit'], 'context': plan['context'],
                   'shard': shard['id'], 'results': results, 'status': 'incomplete' if failures else 'complete'}
        pb.write(out/'summary.json', summary)
        if not failures:
            pb.write(out/'completed.json', {'plan_id': plan['plan_id'], 'summary_sha256': pb.digest(out/'summary.json')})
        return out

    def test_dependency_partition(self):
        plan = self.plan()
        self.assertEqual(len(plan['shards']), 2)
        self.assertEqual(plan['shards'][0]['problems'], ['a', 'b'])
        self.assertEqual(self.plan('b')['selected'], ['a', 'b'])

    def test_retry_and_context_drift(self):
        plan = self.plan()
        self.save_progress({p: self.record(plan, p) for p in ('a', 'c')})
        new = self.plan()
        self.assertEqual(new['selected'], ['a', 'b'])
        self.assertEqual(new['skipped'], ['c'])
        self.assertEqual(self.plan(force=True)['selected'], ['a', 'b', 'c'])
        self.put('AxiomInfer.lean', 'changed\n')
        self.assertEqual(self.plan()['selected'], ['a', 'b', 'c'])

    def test_candidate_change_invalidates_descendants(self):
        plan = self.plan()
        self.save_progress({p: self.record(plan, p) for p in ('a','b','c')})
        self.bank['problems'][0]['candidates'][0]['proofs']['PROOF'] = 'exact True.intro'
        self.save_bank()
        self.assertEqual(self.plan()['selected'], ['a','b'])

    def test_invalid_bank(self):
        original = copy.deepcopy(self.bank)
        for changes in ({'depends_on': ['b']}, {'depends_on': ['missing']},
                        {'template': '../not-present'}, {'theorems': ['target_b']},
                        {'candidates': [{'id': 'x', 'proofs': {}}]}):
            with self.subTest(changes=changes):
                self.bank = copy.deepcopy(original)
                self.bank['problems'][0].update(changes)
                self.save_bank()
                with self.assertRaises(ValueError):
                    self.plan()
        self.bank = original
        self.bank['problems'][1]['depends_on'] = []
        self.save_bank()
        with self.assertRaisesRegex(ValueError, 'undeclared batch import'):
            self.plan()

    def test_axiom_audit(self):
        self.assertEqual(pb.parse_audit("'x' does not depend on any axioms", ['x']), {'x': []})
        self.assertEqual(pb.parse_audit("'x' depends on axioms: [propext, Quot.sound, Classical.choice]", ['x']),
                         {'x': ['Classical.choice', 'Quot.sound', 'propext']})
        for text in ('', "'x' depends on axioms: [sorryAx]", "'x' does not depend on any axioms\n'x' does not depend on any axioms"):
            with self.assertRaises(ValueError):
                pb.parse_audit(text, ['x'])

    def test_collect_partial_then_skip(self):
        plan = self.plan()
        self.fake_shard(plan, plan['shards'][0], failures=('b',))
        self.fake_shard(plan, plan['shards'][1])
        out = self.root/'combined'
        result = pb.collect(plan, self.root/'artifacts', out, self.root)
        self.assertEqual(result['status'], 'incomplete')
        self.assertEqual(result['next_unresolved'], ['b'])
        self.assertFalse((out/'completed.json').exists())
        self.save_progress(pb.read(out/'next-progress.json')['proved'])
        self.assertEqual(self.plan()['selected'], ['a','b'])
        self.assertEqual(self.plan()['skipped'], ['c'])

    def test_missing_or_tampered_evidence(self):
        plan = self.plan()
        out = self.fake_shard(plan, plan['shards'][0])
        (out/'problems/a/first/lean.log').write_text('tampered', encoding='utf-8')
        result = pb.collect(plan, self.root/'artifacts', self.root/'combined', self.root)
        self.assertEqual(result['results']['a']['status'], 'invalid_evidence')
        self.assertEqual(result['results']['b']['status'], 'invalid_evidence')
        self.assertEqual(result['results']['c']['status'], 'missing_or_invalid_shard')
        self.assertEqual(result['retained_proved'], 0)

    def test_complete_and_no_work(self):
        plan = self.plan()
        for shard in plan['shards']:
            self.fake_shard(plan, shard)
        out = self.root/'combined'
        result = pb.collect(plan, self.root/'artifacts', out, self.root)
        self.assertEqual(result['status'], 'complete')
        self.assertTrue((out/'completed.json').exists())
        self.save_progress(pb.read(out/'next-progress.json')['proved'])
        next_plan = self.plan()
        self.assertEqual(next_plan['selected'], [])
        self.assertEqual(pb.collect(next_plan, self.root/'artifacts', self.root/'empty', self.root)['retained_proved'], 3)

    def test_no_completion_marker(self):
        plan = self.plan('c')
        out = self.fake_shard(plan, plan['shards'][0])
        (out/'completed.json').unlink()
        result = pb.collect(plan, self.root/'artifacts', self.root/'combined', self.root)
        self.assertEqual(result['status'], 'incomplete')
        self.assertEqual(result['retained_proved'], 1)


    def collect_cli(self, plan, expected_exit):
        path = self.root/'plan.json'
        pb.write(path, plan)
        out = self.root/'combined'
        actual = collector.main(['--plan', str(path), '--artifacts', str(self.root/'artifacts'),
                                 '--out', str(out)], root=self.root)
        self.assertEqual(actual, expected_exit)
        return pb.read(out/'collection.json'), out

    def test_actions_collection_succeeds_when_proofs_fail(self):
        plan = self.plan()
        self.fake_shard(plan, plan['shards'][0], failures=('b',))
        self.fake_shard(plan, plan['shards'][1])
        receipt, out = self.collect_cli(plan, 0)
        self.assertEqual(receipt['collection_status'], 'complete')
        self.assertEqual(receipt['proof_batch_status'], 'incomplete')
        self.assertTrue(receipt['all_shards_collected'])
        self.assertEqual(receipt['counts'], {'proved': 2, 'unresolved': 1})
        self.assertEqual(receipt['next_unresolved'], ['b'])
        self.assertFalse((out/'completed.json').exists())
        self.assertEqual(set(pb.read(out/'next-progress.json')['proved']), {'a', 'c'})

    def test_actions_collection_reports_partial_shards(self):
        plan = self.plan()
        self.fake_shard(plan, plan['shards'][0])
        receipt, _ = self.collect_cli(plan, 0)
        self.assertEqual(receipt['collection_status'], 'partial')
        self.assertEqual(receipt['missing_shards'], [1])
        self.assertEqual(receipt['proof_batch_status'], 'incomplete')
        self.assertEqual(receipt['next_unresolved'], ['c'])

    def test_actions_collection_keeps_setup_failure_diagnostics(self):
        plan = self.plan()
        self.put('artifacts/shard-0/setup-lean.log', 'setup failed')
        self.fake_shard(plan, plan['shards'][1])
        receipt, _ = self.collect_cli(plan, 0)
        self.assertEqual(receipt['collection_status'], 'partial')
        self.assertEqual(receipt['unusable_shards'], [0])
        self.assertTrue(receipt['all_shards_collected'])
        self.assertEqual(receipt['retained_proved'], 1)

    def test_actions_collection_fails_if_all_shards_absent(self):
        plan = self.plan()
        receipt, _ = self.collect_cli(plan, 1)
        self.assertEqual(receipt['collection_status'], 'no_evidence')
        self.assertEqual(receipt['missing_shards'], [0, 1])
        self.assertEqual(receipt['retained_proved'], 0)

    def test_actions_collection_rejects_tampered_proof(self):
        plan = self.plan()
        out = self.fake_shard(plan, plan['shards'][0])
        self.fake_shard(plan, plan['shards'][1])
        (out/'problems/a/first/lean.log').write_text('tampered', encoding='utf-8')
        receipt, _ = self.collect_cli(plan, 1)
        self.assertEqual(receipt['collection_status'], 'invalid_evidence')
        self.assertEqual(receipt['invalid_shards'], [0])
        self.assertEqual(receipt['retained_proved'], 1)

    def test_actions_collection_rejects_mismatched_shard(self):
        plan = self.plan()
        out = self.fake_shard(plan, plan['shards'][0])
        summary = pb.read(out/'summary.json')
        summary['commit'] = 'wrong'
        pb.write(out/'summary.json', summary)
        self.fake_shard(plan, plan['shards'][1])
        receipt, _ = self.collect_cli(plan, 1)
        self.assertEqual(receipt['collection_status'], 'invalid_evidence')
        self.assertEqual(receipt['invalid_shards'], [0])

    def test_actions_collection_no_work_succeeds(self):
        plan = self.plan()
        self.save_progress({p: self.record(plan, p) for p in ('a', 'b', 'c')})
        receipt, out = self.collect_cli(self.plan(), 0)
        self.assertEqual(receipt['collection_status'], 'complete')
        self.assertEqual(receipt['proof_batch_status'], 'complete')
        self.assertEqual(receipt['expected_shards'], [])
        self.assertEqual(receipt['retained_proved'], 3)
        self.assertTrue((out/'completed.json').exists())


if __name__ == '__main__':
    unittest.main()

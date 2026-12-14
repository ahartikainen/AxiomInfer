"""Incremental transport/receipt checks; synthetic logs are not Lean evidence."""
import contextlib
import copy
import io
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from tools import hosted_pre_rust as hosted
from tools import incremental_pre_rust as inc
from tools import manage_development_artifacts as artifacts


class FakeHistory:
    def __init__(self, path, baseline, source):
        self.path = path
        self.baseline = baseline
        self.source = source
        self.downloads = 0

    def candidates(self, current):
        yield self.baseline, self.source

    def require_run(self, origin, current):
        if origin['run_id'] not in ('100', '101') or origin['run_id'] == current['run_id']:
            raise ValueError('untrusted run')
        inc.require_ancestor(origin['commit'], current['commit'])

    def extract(self, source, directory, current):
        if source != self.source:
            raise ValueError('wrong artifact metadata')
        self.require_run(source['identity'], current)
        self.downloads += 1
        shutil.copytree(self.path, directory)
        return artifacts.verify_bundle(directory, source['identity'])


class IncrementalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = hosted.pre.check()
        cls.commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=inc.ROOT, text=True).strip()
        # Across different runs the same commit is also a valid ancestor.
        # Do not assume the previous commit changed only transport: future
        # algorithm patches may legitimately modify this suite's proof source.
        cls.old_commit = cls.commit
        cls.old = {'commit': cls.old_commit, 'run_id': '100', 'attempt': 1}
        cls.current = {'commit': cls.commit, 'run_id': '101', 'attempt': 1}

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.bundle = self.root / 'bundle'
        self.bundle.mkdir()
        self.src = inc.receipt_path(self.bundle, self.old, 'round82')
        self.out = self.root / 'out'
        self.source = {'identity': self.old, 'artifact_id': 123, 'digest': 'sha256:' + 'a'*64}
        self.api = FakeHistory(self.bundle, self.old, self.source)
        self.capture = contextlib.redirect_stdout(io.StringIO())
        self.capture.__enter__()
        self.addCleanup(self.capture.__exit__, None, None, None)
        inc.source_inventory.cache_clear()
        self.addCleanup(inc.source_inventory.cache_clear)

    def make_original(self, fail=False):
        # Exact historical plan; only the transport collector/workflow changed
        # in Round 94. All fixture text and Lean source hashes are retained.
        plan, texts, axioms = hosted.make_plan('round82', self.registry)
        for path in plan['source_sha256']:
            plan['source_sha256'][path] = inc.sha(inc.historical(self.old['commit'], path))
        with (patch.object(hosted, 'make_plan', return_value=(plan, texts, axioms)),
              patch.object(hosted, 'identity', return_value=self.old),
              patch.object(hosted, 'verify_hosted_toolchain', return_value=hosted.expected_toolchain()),
              patch.object(hosted, 'hosted_environment', return_value={}),
              patch.object(hosted, 'run_logged', side_effect=self.process(fail))):
            report = hosted.run_suite('round82', self.src)
        # Hosted upload excludes compiled outputs.
        shutil.rmtree(self.src / 'olean')
        self.seal(self.bundle, self.old)
        return report

    @staticmethod
    def process(fail):
        def execute(argv, **kwargs):
            log = kwargs['log']
            log.touch()
            if '-o' in argv:
                Path(argv[argv.index('-o')+1]).write_bytes(b'simulated olean')
            elif argv[-1].endswith('Axioms.lean'):
                source = Path(argv[-1]).read_text()
                log.write_text(''.join(f"'{line.removeprefix('#print axioms ')}' depends on axioms: [propext]\n"
                                       for line in source.splitlines() if line.startswith('#print axioms ')))
            elif fail:
                return 124
            return 0
        return execute

    @staticmethod
    def seal(directory, identity):
        files = {k:v for k,v in artifacts.inventory(directory).items() if k not in ('bundle.json','README.md')}
        hosted.write(directory/'bundle.json', {'schema_version':1,'identity':identity,'status':'passed',
                     'native_l4':0,'ready_for_full_rust':False,'files':files})
        (directory/'README.md').write_text('Synthetic archive for testing only')

    def test_round93_transport_only_migration_and_reuse(self):
        report = self.make_original()
        self.assertEqual(report['status'], 'passed')
        self.assertTrue(inc.try_reuse('round82', self.out, self.current, self.api, self.registry))
        self.assertEqual((self.out/'report.json').read_bytes(), (self.src/'report.json').read_bytes())
        result = inc.verify_current('round82', self.out, self.current, self.registry, self.api)
        self.assertEqual((result['execution'], result['passed_cases'], result['checked_theorems']), ('reused',264,45))
        self.assertEqual(result['origin'], self.old)
        self.assertEqual(self.api.downloads, 2)
        # The collector downloads each distinct source archive once.
        inc.verify_current('round82', self.out, self.current, self.registry, self.api)
        self.assertEqual(self.api.downloads, 2)
        self.assertFalse((self.out/'olean').exists())

    def test_failed_suite_not_reused(self):
        self.assertEqual(self.make_original(fail=True)['status'], 'incomplete')
        self.assertFalse(inc.try_reuse('round82', self.out, self.current, self.api, self.registry))
        self.assertFalse(self.out.exists())

    def test_altered_archive_or_receipt_not_reused(self):
        self.make_original()
        (self.src/'logs/guard-0000.log').write_text('altered')
        self.assertFalse(inc.try_reuse('round82', self.out, self.current, self.api, self.registry))
        self.seal(self.bundle,self.old)  # even a rehashed bundle is insufficient
        self.assertFalse(inc.try_reuse('round82', self.out, self.current, self.api, self.registry))

    def test_current_recheck_rejects_full_mode_and_tampering(self):
        self.make_original()
        self.assertTrue(inc.try_reuse('round82', self.out, self.current, self.api, self.registry))
        with patch.dict(os.environ, {'AUDIT_MODE':'full'}):
            with self.assertRaises(ValueError):
                inc.verify_current('round82',self.out,self.current,self.registry,self.api)
        # Changing a byte in a log invalidates the historical receipt.
        (self.out/'logs/guard-0000.log').write_text('tampered')
        with self.assertRaises(ValueError):
            inc.verify_current('round82',self.out,self.current,self.registry,self.api)

    def test_source_bundle_inventory_catches_extra_or_changed_files(self):
        self.make_original()
        self.assertTrue(inc.try_reuse('round82',self.out,self.current,self.api,self.registry))
        (self.out/'extra.txt').write_text('not present in original bundle')
        with self.assertRaisesRegex(ValueError,'archived receipt'):
            inc.verify_current('round82',self.out,self.current,self.registry,self.api)

    def test_reuse_across_two_runs_preserves_original_identity(self):
        self.make_original()
        self.assertTrue(inc.try_reuse('round82',self.out,self.current,self.api,self.registry))
        second = self.root/'second'; second.mkdir()
        dest = inc.receipt_path(second,self.current,'round82')
        dest.parent.mkdir(); shutil.copytree(self.out,dest)
        self.seal(second,self.current)
        next_ctx = {**self.current,'run_id':'102'}
        source2 = {'identity':self.current,'artifact_id':456,'digest':'sha256:'+'b'*64}
        api2 = FakeHistory(second,self.current,source2)
        third = self.root/'third'
        self.assertTrue(inc.try_reuse('round82',third,next_ctx,api2,self.registry))
        self.assertEqual(inc.verify_current('round82',third,next_ctx,self.registry,api2)['origin'],self.old)
        self.assertEqual((third/'report.json').read_bytes(),(self.src/'report.json').read_bytes())

    def test_execution_policy_changes_invalidate(self):
        old = (inc.ROOT/inc.DRIVER_PATH).read_bytes()
        new = old.replace(b"'-j', '1'",b"'-j', '2'")
        self.assertNotEqual(inc.driver_profile(old), inc.driver_profile(new))
        old = (inc.ROOT/inc.WORKFLOW_PATH).read_bytes()
        new = old.replace(b'--module-timeout 2400',b'--module-timeout 2401')
        self.assertNotEqual(inc.workflow_profile(old),inc.workflow_profile(new))
        new = old.replace(b'suite: [VIRun,',b'suite: [new-suite, VIRun,')
        self.assertEqual(inc.workflow_profile(old),inc.workflow_profile(new))

    def test_mismatch_and_changed_plan_replay(self):
        self.make_original()
        plan, texts, axioms = hosted.make_plan('round82',self.registry)
        changed = copy.deepcopy(plan); changed['shards'][0]['sha256']='f'*64
        with patch.object(hosted,'make_plan',return_value=(changed,texts,axioms)):
            self.assertFalse(inc.try_reuse('round82',self.out,self.current,self.api,self.registry))
        with patch.object(self.api,'require_run',side_effect=ValueError('not an ancestor')):
            self.assertFalse(inc.try_reuse('round82',self.out,self.current,self.api,self.registry))
        self.assertFalse(self.out.exists())

    def test_wrong_historical_file_hash_fails_closed(self):
        self.make_original()
        report = inc.read(self.src/'report.json')
        path = report['plan']['fixture']
        report['plan']['source_sha256'][path]='0'*64
        hosted.write(self.src/'report.json',report)
        self.seal(self.bundle,self.old)
        self.assertFalse(inc.try_reuse('round82',self.out,self.current,self.api,self.registry))

    def test_api_metadata_requires_trusted_workflow_branch_and_repository(self):
        api = inc.GitHubHistory.__new__(inc.GitHubHistory)
        api.repo = 'owner/repo'; api.repo_id = 42; api.branch = 'main'
        api.workflow_id = 123; api.run_id = self.current['run_id']
        run = {'id': int(self.old['run_id']), 'head_sha': self.old['commit'],
               'workflow_id': 123, 'head_branch': 'main', 'event': 'workflow_dispatch',
               'status': 'completed', 'conclusion': 'success', 'run_attempt': 1,
               'repository': {'id': 42}, 'head_repository': {'id': 42}}
        with patch.object(api, 'run', return_value=run):
            self.assertEqual(api.require_run(self.old,self.current), run)
            for k, v in [('head_repository',{'id':43}),('head_branch','fork'),
                         ('workflow_id',124),('event','pull_request'),('status','in_progress'),
                         ('conclusion','cancelled')]:
                bad = dict(run); bad[k]=v
                with patch.object(api,'run',return_value=bad):
                    with self.assertRaises(ValueError):
                        api.require_run(self.old,self.current)
        row = {'id': 123, 'name': artifacts.combined_name(self.old), 'expired': False,
               'digest': 'sha256:' + 'a'*64,
               'workflow_run': {'id': int(self.old['run_id']), 'head_sha': self.old['commit'],
                                'repository_id': 42, 'head_repository_id': 42}}
        self.assertEqual(api.source(row,self.old),self.source)
        for k,v in [('expired',True),('digest',''),('name','other')]:
            with self.assertRaises(ValueError):
                api.source({**row,k:v},self.old)



if __name__ == '__main__':
    unittest.main()

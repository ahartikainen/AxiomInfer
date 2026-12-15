"""Consolidation protocol checks; synthetic transcripts are not proof evidence."""
import contextlib
import io
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from tools import collect_development_evidence as bundle
from tools import hosted_pre_rust as hosted


class DevelopmentEvidenceTests(unittest.TestCase):
    current = {'commit': 'abc', 'run_id': '123', 'attempt': 2}

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.native_verify = patch.object(bundle.native, 'verify', return_value={'status': 'passed_candidate_audit', 'native_l4': 0})
        self.native_verify.start()
        self.addCleanup(self.native_verify.stop)
        self.bridge_verify = patch.object(bundle.bridge, 'verify', return_value={'status': 'matched_reviewed_mir', 'native_l4': 0})
        self.bridge_verify.start()
        self.addCleanup(self.bridge_verify.stop)

    def regression(self, attempt, rc=0):
        path = self.root / 'regression-receipts' / f'AxiomInfer-regression-123-{attempt}'
        path.mkdir(parents=True)
        (path / 'regression.log').write_text('simulated test output\n')
        (path / 'native').mkdir()
        (path / 'native/native-report.json').write_text('simulated candidate receipt\n')
        (path / 'native' / bundle.bridge.RECEIPT).write_text('simulated bridge receipt\n')
        with patch.object(hosted, 'identity', return_value={**self.current, 'attempt': attempt}):
            bundle.record_regression(path, rc)
        return path

    def test_latest_attempt_same_run_and_tamper(self):
        older = self.regression(1)
        path = self.regression(2, 1)
        self.regression(3)
        result = bundle.verify_regression(path.parent, self.current)
        self.assertEqual((result['status'], result['attempt']), ('incomplete', 2))
        (path / 'regression.log').write_text('changed')
        with self.assertRaises(ValueError):
            bundle.verify_regression(path.parent, self.current)
        self.assertEqual(bundle.verify_regression(older.parent, {**self.current, 'attempt': 1})['status'], 'passed')
        with self.assertRaises(ValueError):
            bundle.verify_regression(older.parent, {**self.current, 'run_id': 'wrong'})

    def test_regression_missing_native_evidence_rejected(self):
        path = self.regression(2)
        (path / 'native/native-report.json').unlink()
        with patch.object(hosted, 'identity', return_value=self.current):
            bundle.record_regression(path, 0)
        with self.assertRaises(ValueError):
            bundle.verify_regression(path.parent, self.current)

    def test_regression_missing_bridge_evidence_rejected(self):
        path = self.regression(2)
        (path / 'native' / bundle.bridge.RECEIPT).unlink()
        with patch.object(hosted, 'identity', return_value=self.current):
            bundle.record_regression(path, 0)
        with self.assertRaises(ValueError):
            bundle.verify_regression(path.parent, self.current)

    def test_regression_wrong_commit_rejected(self):
        path = self.regression(2)
        with self.assertRaises(ValueError):
            bundle.verify_regression(path.parent, {**self.current, 'commit': 'wrong'})

    def make_provider(self):
        registry = bundle.gaussian.check(bundle.ROOT)
        artifact = self.root / 'provider-receipts' / 'AxiomInfer-rm-gaussian-provider-audit-abc-123-1'
        local = artifact / 'local/rm-gaussian-provider'
        (local / 'logs').mkdir(parents=True)
        (local / 'convergence').mkdir()
        for name in (bundle.gaussian.REGISTRY.name, 'rm-convergence-provider-audit-receipt.json'):
            (artifact / name).write_bytes((bundle.ROOT / 'verification' / name).read_bytes())
        dependency = local / 'convergence/rm-convergence-provider-audit.json'
        dependency.write_text('{}\n')
        hosted.write(local / 'toolchain.json', hosted.expected_toolchain())
        def process(log, source=None):
            log.write_text('simulated output\n')
            row = {'returncode': 0, 'timeout': False, 'log_sha256': hosted.digest(log)}
            if source is not None:
                row['source_sha256'] = source
            return row
        modules = {r['module']: process(local / 'logs' / (r['module'] + '.log'), r['sha256']) for r in registry['modules']}
        smokes = {r['path']: process(local / 'logs' / (Path(r['path']).stem + '.log'), r['sha256']) for r in registry['smokes']}
        names = [name for r in registry['modules'] for name in r['theorems']]
        (local / 'Audit.lean').write_text('import AxiomInferGaussianProvider\n\n' + '\n'.join('#print axioms ' + name for name in names) + '\n')
        log = local / 'axioms.log'
        log.write_text(''.join(f"'{name}' depends on axioms: [propext]\n" for name in names))
        audit = {'returncode': 0, 'timeout': False, 'log_sha256': hosted.digest(log), 'axioms': {n: ['propext'] for n in names}}
        hosted.write(local / 'rm-gaussian-provider-audit.json', {
            'schema_version': 1, 'commit': 'abc', 'source_context': registry['source_context'],
            'registry_sha256': hosted.digest(bundle.ROOT / bundle.gaussian.REGISTRY),
            'native_l4': [], 'phase': 'complete', 'status': 'rm_gaussian_provider_reference_kernel_checked',
            'core_build': {'returncode': 0}, 'convergence_report_sha256': hosted.digest(dependency),
            'modules': modules, 'smokes': smokes, 'audit': audit})
        return local

    def test_provider_verifies_and_rejects_bad_log(self):
        local = self.make_provider()
        parent = self.root / 'provider-receipts'
        report = bundle.verify_provider(parent, self.current)
        self.assertEqual((report['status'], report['attempt'], report['checked_theorems'], report['smokes']), ('passed', 1, 17, 2))
        (local / 'axioms.log').write_text('tampered log')
        with self.assertRaises(ValueError):
            bundle.verify_provider(parent, self.current)

    def test_provider_latest_invalid_does_not_fall_back(self):
        self.make_provider()
        parent = self.root / 'provider-receipts'
        (parent / 'AxiomInfer-rm-gaussian-provider-audit-abc-123-2').mkdir()
        with self.assertRaises(OSError):
            bundle.verify_provider(parent, self.current)

    def test_bundle_incomplete_on_missing_receipt_or_failed_job(self):
        jobs = {'MATRIX_RESULT': 'success', 'REGRESSION_RESULT': 'success', 'PROVIDER_RESULT': 'success'}
        summary = self.root / 'pre-rust-summary'
        summary.mkdir()
        hosted.write(summary / 'summary.json', {
            'identity': self.current, 'status': 'passed', 'native_l4': 0, 'ready_for_full_rust': False,
            'workflow_jobs': {k: v for k, v in jobs.items() if k != 'PROVIDER_RESULT'},
            'registered_passed': 91, 'registered_cases': 91, 'reference_passed': 2168,
            'reference_cases': 2168, 'checked_theorems': 287, 'reference_theorems': 287,
            'open_pre_rust_gates': 126, 'deferred_case_count': 26})
        self.make_provider()
        with (patch.object(hosted, 'identity', return_value=self.current),
              patch.dict(os.environ, {**jobs, 'GITHUB_STEP_SUMMARY': ''}),
              contextlib.redirect_stdout(io.StringIO())):
            result = bundle.collect(self.root)
            self.assertEqual(result['status'], 'incomplete')
            self.assertEqual(result['results']['regression']['status'], 'missing_or_invalid')
            with patch.object(hosted, 'identity', return_value=self.current):
                self.regression(2)
            result = bundle.collect(self.root)
            self.assertEqual(result['status'], 'passed')
            self.assertFalse(result['ready_for_full_rust'])
            self.assertEqual(result['native_l4'], 0)
            self.assertIn('regression-receipts/AxiomInfer-regression-123-2/regression.log', result['files'])
            with patch.dict(os.environ, {'PROVIDER_RESULT': 'failure'}):
                self.assertEqual(bundle.collect(self.root)['status'], 'incomplete')


if __name__ == '__main__':
    unittest.main()

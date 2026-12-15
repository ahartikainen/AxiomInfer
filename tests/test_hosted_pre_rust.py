"""Exercise the hosted audit protocol without pretending to execute Lean."""
import contextlib
import io
import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from tools import hosted_pre_rust as hosted


class HostedPreRustTests(unittest.TestCase):
    origin = {'commit': 'abc', 'run_id': '123', 'attempt': 1}

    @classmethod
    def setUpClass(cls):
        cls.registry = hosted.pre.check()
        cls.pins = hosted.expected_toolchain()

    def test_exact_frozen_inventory_and_counts(self):
        totals = {}
        all_cases = set()
        all_theorems = set()
        for suite in hosted.SUITES:
            plan, _, _ = hosted.make_plan(suite, self.registry)
            ids = [case for shard in plan['shards'] for case in shard['case_ids']]
            self.assertEqual(len(ids), len(set(ids)))
            self.assertFalse(all_cases.intersection(ids))
            self.assertFalse(all_theorems.intersection(plan['theorems']))
            all_cases.update(ids)
            all_theorems.update(plan['theorems'])
            totals[suite] = len(ids), len(plan['theorems'])
        self.assertEqual([totals[k][0] for k in hosted.REGISTERED], [17, 41, 33])
        self.assertEqual(sum(totals[k][0] for k in hosted.REFERENCES), 4199)
        self.assertEqual(len(all_theorems), 457)
        self.assertEqual(self.registry['open_pre_rust_gates'], 126)
        self.assertEqual(self.registry['deferred_case_count'], 26)

    def test_packed_vi_preserves_all_original_predicates(self):
        plan, texts, _ = hosted.make_plan('VIRun', self.registry)
        guards = [line for text in texts for line in text.splitlines() if line.startswith('#guard ')]
        # Round 90 frozen predicates: update helpers change, not schedules,
        # tolerances, expected rational values, or the failure case.
        self.assertEqual(len(guards), 17)
        self.assertEqual(hosted.text_sha('\n'.join(guards) + '\n'),
                         '7f1d0fb1a3283a4f94e6ca48a40cb4e6e06e3663f44e18b08f1764e7e1fa85ee')
        self.assertTrue(all('VIReference.packedMFStep' in text and
                            'VIReference.packedFRStep' in text for text in texts))
        for name in ('packed_mf_step_eq', 'packed_fr_step_eq', 'packed_mf_run_eq', 'packed_fr_run_eq'):
            self.assertIn('AxiomInfer.VIReference.' + name, plan['theorems'])
        trace = hosted.vi_diagnostic.source(texts[5], 'virun-006')
        self.assertIn('packedFRGradient', trace)
        self.assertIn('packedUpdate', trace)
        self.assertNotIn('eagerFRGradient', trace)

    def simulated_run(self, suite, out, *, fail_first_guard=False, fail_module=False, bad_axiom=False):
        plan, _, _ = hosted.make_plan(suite, self.registry)
        invoked = []
        def process(argv, **kwargs):
            log = kwargs['log']
            log.touch()
            if '-o' in argv:
                dest = Path(argv[argv.index('-o') + 1])
                invoked.append('module')
                if fail_module:
                    log.write_bytes(b'compiler error\n')
                    return 1
                dest.write_bytes(b'simulated compiler output')
                dest.with_suffix('.olean.private').write_bytes(b'simulated split artifact')
            elif argv[-1].endswith('Axioms.lean'):
                invoked.append('axiom')
                axiom = 'sorryAx' if bad_axiom else 'propext'
                for name in plan['theorems']:
                    with log.open("ab") as stream:
                        stream.write(f"'{name}' depends on axioms: [{axiom}]\n".encode())
            elif '--run' in argv:
                invoked.append('diagnostic')
                log.write_bytes(b'simulated diagnostic success\n')
            else:
                invoked.append('guard')
                if fail_first_guard and invoked.count('guard') == 1:
                    log.write_bytes(b'simulated timeout\n')
                    return 124
            return 0
        with (patch.object(hosted, 'identity', return_value=self.origin),
              patch.object(hosted, 'hosted_environment', return_value={}),
              patch.object(hosted, 'verify_hosted_toolchain', return_value=self.pins),
              patch.object(hosted, 'run_logged', side_effect=process),
              contextlib.redirect_stdout(io.StringIO())):
            result = hosted.run_suite(suite, out)
        return result, invoked

    def test_timeout_does_not_skip_later_shards(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / 'suite'
            report, called = self.simulated_run('VIRun', out, fail_first_guard=True)
            self.assertEqual(called.count('guard'), 17)
            self.assertEqual(called.count('diagnostic'), 1)
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual(report['shards']['0000']['returncode'], 124)
            # A later attempt may consume valid evidence from this run only.
            result = hosted.verify_report('VIRun', out, {**self.origin, 'attempt': 2}, self.registry)
            self.assertEqual(result['passed_cases'], 16)
            self.assertEqual(result['diagnostics'], {'virun-001': 0})
            self.assertEqual(result['failed_or_timed_out_shard_ids'], ['virun-001'])
            self.assertEqual(result['not_run_ids'], [])
            self.assertEqual(result['status'], 'incomplete')

    def test_module_failure_blocks_guards(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / 'suite'
            report, called = self.simulated_run('VIRun', out, fail_module=True)
            self.assertEqual(called, ['module'])
            self.assertEqual(report['status'], 'incomplete')
            result = hosted.verify_report('VIRun', out, self.origin, self.registry)
            self.assertEqual(result['passed_cases'], 0)
            self.assertEqual(len(result['not_run_ids']), 17)

    def test_valid_reference_receipt_and_tamper_rejection(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / 'suite'
            report, _ = self.simulated_run('round82', out)
            self.assertEqual(report['status'], 'passed')
            result = hosted.verify_report('round82', out, self.origin, self.registry)
            self.assertEqual((result['passed_cases'], result['checked_theorems']), (264, 45))
            self.assertEqual(result['status'], 'passed')
            for wrong in ({**self.origin, 'commit': 'different'}, {**self.origin, 'run_id': 'other'}):
                with self.assertRaises(ValueError):
                    hosted.verify_report('round82', out, wrong, self.registry)
            guard = out / 'shards/0000.lean'
            original = guard.read_bytes()
            guard.write_bytes(original + b'\n-- changed\n')
            with self.assertRaises(ValueError):
                hosted.verify_report('round82', out, self.origin, self.registry)
            guard.write_bytes(original)
            (out / 'logs/guard-0000.log').write_bytes(b'changed log')
            with self.assertRaises(ValueError):
                hosted.verify_report('round82', out, self.origin, self.registry)

    def test_invalid_axiom_never_passes(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / 'suite'
            report, _ = self.simulated_run('round82', out, bad_axiom=True)
            self.assertEqual(report['status'], 'incomplete')
            self.assertIn('unexpected or duplicate axiom', report['error'])
            with self.assertRaises(ValueError):
                hosted.verify_report('round82', out, self.origin, self.registry)

    def test_missing_context_or_overclaimed_pass_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / 'suite'
            self.simulated_run('VIRun', out, fail_first_guard=True)
            target = out / 'report.json'
            report = json.loads(target.read_text())
            report['status'] = 'passed'
            hosted.write(target, report)
            with self.assertRaises(ValueError):
                hosted.verify_report('VIRun', out, self.origin, self.registry)
            report['status'] = 'incomplete'
            del report['context_rechecked']
            hosted.write(target, report)
            with self.assertRaises(ValueError):
                hosted.verify_report('VIRun', out, self.origin, self.registry)

    def test_missing_artifacts_fail_closed(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / 'summary'
            with (patch.object(hosted, 'identity', return_value=self.origin),
                  patch.dict(os.environ, {'MATRIX_RESULT': 'failure', 'REGRESSION_RESULT': 'success', 'GITHUB_STEP_SUMMARY': ''}),
                  contextlib.redirect_stdout(io.StringIO())):
                report = hosted.collect(Path(d) / 'missing', out)
            self.assertEqual(report['status'], 'incomplete')
            self.assertEqual((report['registered_cases'], report['registered_passed']), (91, 0))
            self.assertEqual((report['reference_cases'], report['checked_theorems']), (4199, 0))
            self.assertEqual(report['open_pre_rust_gates'], 126)
            self.assertFalse(report['ready_for_full_rust'])
            self.assertEqual(report['native_l4'], 0)


if __name__ == '__main__':
    unittest.main()

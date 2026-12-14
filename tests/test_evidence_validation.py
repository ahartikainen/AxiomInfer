"""Regression tests for bounded, read-only retained evidence traversal."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import zipfile

from tools import audit_rm_convergence_provider as convergence
from tools import integrate_proofs
from tools import proof_batch as pb
from tools import retain_rm_completion_provider_audit as completion
from tools.evidence_validation import cached_check, validation_scope


class EvidenceValidationTests(unittest.TestCase):
    def test_shared_dependency_only_once_per_traversal(self):
        calls = []

        @cached_check
        def leaf(root):
            calls.append(root)
            return {'valid': [True]}

        @validation_scope
        def parent(root):
            first = leaf(root)
            first['valid'].append(False)
            self.assertEqual(leaf(root=root), {'valid': [True]})

        parent(pb.ROOT)
        self.assertEqual(len(calls), 1)
        parent(pb.ROOT)
        self.assertEqual(len(calls), 2)

    def test_exception_discards_session_and_failures_not_cached(self):
        calls = []

        @cached_check
        def leaf(root):
            calls.append(root)
            if len(calls) == 1:
                raise ValueError('invalid evidence')
            return {'ok': True}

        @validation_scope
        def parent(root):
            with self.assertRaisesRegex(ValueError, 'invalid evidence'):
                leaf(root)
            self.assertEqual(leaf(root), {'ok': True})
            raise RuntimeError('outer failure')

        with self.assertRaisesRegex(RuntimeError, 'outer failure'):
            parent(pb.ROOT)
        self.assertEqual(leaf(pb.ROOT), {'ok': True})
        self.assertEqual(len(calls), 3)

    def test_distinct_roots_not_shared_and_fresh_reads(self):
        @cached_check
        def leaf(root):
            return (root/'source').read_bytes()

        @validation_scope
        def compare(a, b):
            self.assertEqual(leaf(a), b'one')
            self.assertEqual(leaf(b), b'two')

        with tempfile.TemporaryDirectory() as td:
            a = Path(td)/'a'
            b = Path(td)/'b'
            for path, data in ((a, b'one'), (b, b'two')):
                path.mkdir()
                (path/'source').write_bytes(data)
            compare(a, b)
            (a/'source').write_bytes(b'changed')
            self.assertEqual(leaf(a), b'changed')

    def test_real_convergence_registry_checks_integrated_sources_once(self):
        # Count actual integrated reconstruction, not calls to its wrapper.
        original = integrate_proofs.expected
        with patch.object(integrate_proofs, 'expected', wraps=original) as reconstruct:
            self.assertEqual(convergence.check(), pb.read(pb.ROOT/convergence.REGISTRY))
            self.assertEqual(reconstruct.call_count, 1)
            self.assertEqual(convergence.check(), pb.read(pb.ROOT/convergence.REGISTRY))
            self.assertEqual(reconstruct.call_count, 2)

    def test_fresh_check_rejects_changed_historical_source(self):
        convergence.check()
        target = pb.ROOT/'AxIProvider/Contracts.lean'
        self.assertTrue(target.is_file())
        original = Path.read_bytes

        def changed(path):
            return original(path)+(b'\n-- changed' if path == target else b'')

        with patch.object(Path, 'read_bytes', changed):
            with self.assertRaises(ValueError):
                convergence.check()
        self.assertEqual(convergence.check(), pb.read(pb.ROOT/convergence.REGISTRY))

    def test_supplied_archive_not_memoized_even_inside_one_session(self):
        @validation_scope
        def validate_twice(path):
            completion.validate_archive(path)
            # Replace same archive path with tampered log. A cached archive
            # validator would incorrectly accept this second call.
            with zipfile.ZipFile(path) as src:
                members = {n: src.read(n) for n in src.namelist()}
            members[completion.PREFIX+'axioms.log'] += b'changed\n'
            with zipfile.ZipFile(path, 'w') as dst:
                for name, data in members.items():
                    dst.writestr(name, data)
            with self.assertRaisesRegex(ValueError, 'RM completion provider log mismatch'):
                completion.validate_archive(path)

        with tempfile.TemporaryDirectory() as td:
            path = Path(td)/'evidence.zip'
            path.write_bytes((pb.ROOT/completion.ARCHIVE).read_bytes())
            validate_twice(path)

    def test_active_workflows_are_minimal(self):
        paths = {p.name for p in (pb.ROOT/'.github/workflows').glob('*.yml')}
        self.assertEqual(paths, {'lean.yml', 'proof-batch.yml', 'integrated-proofs.yml', 'development-audit.yml'})
        active = (pb.ROOT/'.github/workflows/development-audit.yml').read_text()
        self.assertIn('name: AxiomInfer development audit', active)
        dispatch = active.split('\npermissions:', 1)[0].split('  workflow_dispatch:\n', 1)[1]
        self.assertEqual(dispatch, ('    inputs:\n      mode:\n'
                                    '        description: Verification mode (incremental reuses unchanged passing suites)\n'
                                    '        type: choice\n        options: [incremental, full]\n'
                                    '        default: incremental'))
        self.assertIn('timeout-minutes: 180', active)
        self.assertIn('if: always()', active)
        self.assertIn('python -u -m tools.audit_rm_gaussian_provider audit', active)


if __name__ == '__main__':
    unittest.main()

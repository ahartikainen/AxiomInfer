"""Fail-closed provider source checks and independent exact HMC fixtures."""
from fractions import Fraction as Q
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import audit_provider as ap
from tools import proof_batch as pb
from tools import proof_batch_resume as resume


class ProviderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = ap.check()

    def test_source_inventory_and_proof_dependencies(self):
        self.assertEqual(len([n for r in self.registry['modules'] for n in r['theorems']]), 13)
        self.assertEqual(set(self.registry['proof_ids']), set(ap.PROOF_IDS)|{'aad-error-finite-sum'})
        self.assertEqual(self.registry['native_l4'], [])
        self.assertEqual(self.registry['source_context'], pb.context()[0])
        self.assertEqual(len(resume.make_plan()['wanted']), 0)

    def test_provider_source_drift(self):
        target = pb.ROOT/'AxIProvider/Contracts.lean'
        original = Path.read_bytes
        def changed(path):
            return original(path)+(b'\n-- changed' if path==target else b'')
        with patch.object(Path, 'read_bytes', changed):
            with self.assertRaisesRegex(ValueError, 'provider source registry differs'):
                ap.check()

    def test_missing_core_build_cannot_certify(self):
        def fail(argv, log, *args):
            log.parent.mkdir(parents=True, exist_ok=True)
            log.write_text('failed build')
            return {'returncode': 1, 'timeout': False}
        with tempfile.TemporaryDirectory() as temp, patch.object(pb, 'verify_toolchain', return_value={}), \
                patch.object(pb, 'execute', side_effect=fail):
            path = Path(temp)/'audit'
            result = ap.audit(path)
            self.assertEqual(result['status'], 'incomplete')
            self.assertIn('core dependency build failed', result['error'])
            self.assertEqual(result, pb.read(path/'provider-audit.json'))

    def test_failed_provider_dependency_cannot_certify(self):
        def ok(argv, log, *args):
            log.parent.mkdir(parents=True, exist_ok=True)
            log.write_text('')
            return {'returncode': 0, 'timeout': False}
        with tempfile.TemporaryDirectory() as temp, patch.object(pb, 'verify_toolchain', return_value={}), \
                patch.object(pb, 'execute', side_effect=ok), \
                patch.object(ap.ip, 'compile_modules', return_value={'status': 'incomplete', 'modules': {}}):
            result = ap.audit(Path(temp)/'audit')
            self.assertEqual(result['status'], 'incomplete')
            self.assertIn('proof dependencies did not pass', result['error'])

    def test_independent_hmc_fixture(self):
        q,p = Q(1),Q(0)
        for expected in [(Q(1,2),-Q(3,4)),(-Q(1,2),-Q(3,4))]:
            p -= q/2
            q += p
            p -= q/2
            self.assertEqual((q,p),expected)


if __name__ == '__main__':
    unittest.main()

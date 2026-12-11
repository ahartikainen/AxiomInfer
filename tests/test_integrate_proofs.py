"""Verify bank-to-library source relocation and fail-closed joint audit logic."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools import integrate_proofs as ip
from tools import proof_batch as pb
from tools import proof_batch_resume as resume


class IntegratedProofTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = ip.check()
        cls.records = pb.read(pb.ROOT/ip.LEDGER)['proved']
        cls.rows = {r['id']:r for r in cls.registry['modules']}

    def test_all_accepted_targets_are_relocated(self):
        self.assertEqual(set(self.rows), set(self.records))
        self.assertEqual(len(self.rows), 277)
        self.assertEqual(self.registry['certification'], 'no_native_l4')
        self.assertEqual(self.registry['source_context'], pb.context()[0])
        plan = resume.make_plan()
        self.assertTrue(set(self.rows) <= set(plan['prior']))
        self.assertFalse(set(self.rows) & set(plan['wanted']))

    def test_only_import_paths_change(self):
        for pid,row in self.rows.items():
            record = self.records[pid]
            source = (pb.ROOT/row['path']).read_text(encoding='utf-8')
            restored = ip.IMPORT.sub(lambda m: m.group(0).replace('import AxIProofs.', 'import InferBatch.',1), source)
            self.assertEqual(pb.sha(restored.encode()),record['source_sha256'],pid)
            self.assertEqual(pb.sha(source.encode()),row['integrated_sha256'],pid)
            self.assertEqual(row['axioms'],record['axioms'])
            self.assertEqual(set(row['theorems']),set(record['axioms']))
            self.assertNotIn('import InferBatch.',source)

    def test_joint_umbrella_order_and_dependency_closure(self):
        seen=set()
        for row in self.registry['modules']:
            self.assertTrue(set(row['depends_on']) <= seen)
            seen.add(row['id'])
        imports = (pb.ROOT/(ip.LIB+'.lean')).read_text().splitlines()
        self.assertEqual(imports,['import '+row['module'] for row in self.registry['modules']])
        subset=ip.select(self.registry,['bank3-finite-perturbed-step'])
        self.assertIn('bank2-finite-minorization-contract',[r['id'] for r in subset])
        self.assertLess(len(subset),len(seen))
        with self.assertRaisesRegex(ValueError,'unknown integrated'):
            ip.select(self.registry,['missing'])

    def test_mutated_source_rejected(self):
        target = pb.ROOT/next(iter(self.rows.values()))['path']
        original = Path.read_bytes
        def changed(path):
            result=original(path)
            return result+b'\n-- changed' if path==target else result
        with patch.object(Path,'read_bytes',changed):
            with self.assertRaisesRegex(ValueError,'differs from audited winner'):
                ip.check()

    def test_extra_source_rejected(self):
        files=ip.file_inventory(pb.ROOT)
        with patch.object(ip,'file_inventory',return_value=files|{Path('AxIProofs/Unexpected.lean')}):
            with self.assertRaisesRegex(ValueError,'inventory differs'):
                ip.check()

    def test_registry_promotion_claim_rejected(self):
        original = pb.read
        def changed(path):
            data=original(path)
            if path==pb.ROOT/ip.REGISTRY:
                data['certification']='native_l4'
            return data
        with patch.object(pb,'read',side_effect=changed):
            with self.assertRaisesRegex(ValueError,'registry or inventory differs'):
                ip.check()

    def test_compile_failure_cannot_certify(self):
        rows=ip.select(self.registry,['bank3-numerics-compare-accept-tighten'])
        def fail(argv,log,*args):
            log.parent.mkdir(parents=True,exist_ok=True)
            log.write_text('kernel error')
            return {'returncode':1,'timeout':False}
        with tempfile.TemporaryDirectory() as temp,patch.object(pb,'execute',side_effect=fail):
            report=ip.compile_modules(self.registry,Path(temp),rows=rows)
            self.assertEqual(report['status'],'incomplete')
            self.assertIsNone(report['audit'])
            self.assertIn('module build failed',report['error'])
            self.assertEqual(report,pb.read(Path(temp)/'integration.json'))

    def test_audit_missing_axiom_output_fails(self):
        rows=ip.select(self.registry,['bank3-numerics-compare-accept-tighten'])
        def fake(argv,log,*args):
            log.parent.mkdir(parents=True,exist_ok=True)
            log.write_text('')
            if '-o' in argv:
                Path(argv[argv.index('-o')+1]).write_bytes(b'fake module for regression test')
            return {'returncode':0,'timeout':False}
        with tempfile.TemporaryDirectory() as temp,patch.object(pb,'execute',side_effect=fake):
            report=ip.compile_modules(self.registry,Path(temp),rows=rows)
            self.assertEqual(report['status'],'incomplete')
            self.assertIn('missing axiom reports',report['error'])


if __name__=='__main__':
    unittest.main()

"""Binding and rejection tests. These synthetic receipts are not Lean proofs."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from tools import hosted_pre_rust as hosted
from tools import native_foundation_audit as foundation
from tools import native_mir_bridge as bridge
from tools import round96_cases as cases
from tools import native_foundation_cases as base


class MirBridgeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.template=(cases.ROOT/bridge.TEMPLATE).read_bytes()
        cls.plan, _, _=hosted.make_plan(bridge.SUITE)

    def test_frozen_original_vectors(self):
        code,data=cases.build()
        self.assertEqual((cases.ROOT/cases.TEST).read_text(encoding='utf-8'),code)
        self.assertEqual((cases.ROOT/cases.DATA).read_text(encoding='utf-8'),data)
        rows=json.loads(data)['cases']
        self.assertEqual(len(rows),688)
        prior=json.loads(base.render()[1])['cases']
        self.assertEqual(len(prior),577)
        for p,q in zip(prior,rows[:577],strict=True):
            self.assertEqual(q['original_case'],p['id'])
            self.assertEqual([q[k] for k in ('kind','args','expected')],[p[k] for k in ('kind','args','expected')])
        self.assertEqual(code.count('\n#guard '),688)
        self.assertEqual(len(self.plan['theorems']),29)

    def test_all_ten_bodies_match(self):
        self.assertEqual(set(bridge.compare(self.template,self.template)),set(foundation.plan.FUNCTIONS))
        self.assertEqual(sum(r['status']=='exact_template_match' for r in foundation.mir_inventory(self.template.decode()).values()),3)

    def test_every_body_change_rejected(self):
        for name, body in bridge.bodies(self.template.decode()).items():
            with self.subTest(name=name):
                changed=self.template.replace(body.encode(), body.replace('return;', 'unreachable;',1).encode(),1)
                self.assertNotEqual(changed,self.template)
                with self.assertRaisesRegex(ValueError, name):
                    bridge.compare(changed,self.template)

    def test_outside_body_mutations_rejected(self):
        for changed in [self.template+b'\n', self.template.replace(b'const 4_usize;',b'const 5_usize;',1)]:
            with self.assertRaises(ValueError):
                bridge.compare(changed,self.template)
        with self.assertRaises(ValueError):
            bridge.compare(self.template+self.template,self.template)

    def test_report_context_and_source_binding(self):
        with tempfile.TemporaryDirectory() as t:
            out=Path(t)
            (out/'native.mir').write_bytes(self.template)
            (out/'native-report.json').write_text('{}\n')
            identity={'commit':'a'*40,'run_id':'1','attempt':1}
            with patch.object(foundation,'verify',return_value={'vectors':577}), patch.object(hosted,'identity',return_value=identity):
                report=bridge.audit(out)
                self.assertEqual(report['native_l4'],0)
                self.assertEqual(report['status'],'matched_reviewed_mir')
                self.assertEqual(bridge.verify(out,identity)['template_matches'],10)
                with self.assertRaises(ValueError):
                    bridge.verify(out,{**identity,'attempt':2})
                report['native_l4']=1
                hosted.write(out/bridge.RECEIPT,report)
                with self.assertRaises(ValueError):
                    bridge.verify(out,identity)

    def test_old_gates_unchanged(self):
        counts=foundation.plan.check()['counts']
        self.assertEqual(counts['open_gates'],378)
        self.assertEqual(counts['native_l4'],0)

if __name__=='__main__':
    unittest.main()

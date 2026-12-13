"""Deterministic fixture and axiom-audit regression tests (no Lean process)."""
import json
import unittest
from collections import Counter
from fractions import Fraction as F

from tools import warmup_reference_cases as cases
from tools import audit_warmup_reference as audit


class WarmupReferenceTest(unittest.TestCase):
    def test_generated_files(self):
        code, data = cases.build()
        self.assertEqual((cases.ROOT/cases.TEST).read_text(encoding='utf-8'),code)
        self.assertEqual((cases.ROOT/cases.DATA).read_text(encoding='utf-8'),data)
        rows=json.loads(data)['cases']
        self.assertEqual(len({r['id'] for r in rows}),len(rows))
        self.assertEqual(sum(line.startswith('#guard ') for line in code.splitlines()),len(rows))
        self.assertEqual(Counter(r['category'] for r in rows)['serialized-split-replay'],50)

    def test_two_pass_oracle(self):
        self.assertEqual(cases.moment([F(1),F(2),F(3)]),(3,F(2),F(2)))
        self.assertEqual(cases.moment([F(10**12),F(10**12)+F(1,100)]),
                         (2,F(10**12)+F(1,200),F(1,20000)))
        self.assertEqual(cases.moment([]),(0,F(0),F(0)))

    def test_axiom_inventory_fail_closed(self):
        name='AxiomInfer.WarmupReference.sample'
        text=f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        self.assertEqual(set(audit.axiom_inventory(text,['sample'])[name]),audit.ALLOWED_AXIOMS)
        for bad in ['',text+'\n'+text,text.replace('propext','sorryAx'),text.replace(name,'Other.sample')]:
            with self.assertRaises(ValueError):
                audit.axiom_inventory(bad,['sample'])
        self.assertEqual(audit.axiom_inventory(f"'{name}' does not depend on any axioms",['sample']),{name:[]})

    def test_all_prefixes_have_exact_and_replay_cases(self):
        data=json.loads(cases.build()[1])
        for s in data['scenarios']:
            name=s['name']; expected=set(range(len(s['positions'])+1))
            for category,key in [('exact-prefix','prefix'),('canonical-json-restore','prefix'),('serialized-split-replay','split')]:
                actual={r['input'][key] for r in data['cases'] if r['category']==category and r['input'].get('scenario')==name}
                self.assertEqual(actual,expected)


if __name__=='__main__':
    unittest.main()

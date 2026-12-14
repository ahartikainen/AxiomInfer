"""Inventory and incremental compatibility, not a substitute for Lean replay."""
import json
import unittest
from tools import round95_cases as cases, round95_plan as ledger
from tools import hosted_pre_rust as hosted


class Round95CampaignTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.status=ledger.build()
        cls.baseline=json.loads((ledger.ROOT/ledger.BASE).read_text())

    def test_exact_frozen_guards(self):
        code,data=cases.build()
        self.assertEqual((cases.ROOT/cases.TEST).read_text(),code)
        self.assertEqual((cases.ROOT/cases.DATA).read_text(),data)
        self.assertEqual(len(json.loads(data)['cases']),629)
        self.assertEqual(code.count('\n#guard '),629)

    def test_ledger_regeneration(self):
        self.assertEqual(json.loads((ledger.ROOT/ledger.OUT).read_text()),self.status)
        self.assertEqual(self.status['counts']['round95_theorems'],57)
        self.assertEqual(self.status['counts']['obligations_with_new_proof_links'],18)

    def test_every_gate_preserved(self):
        self.assertEqual(len(self.status['gate_tasks']),378)
        for previous,current in zip(self.baseline['gate_tasks'],self.status['gate_tasks'],strict=True):
            self.assertEqual({k:current[k] for k in previous},previous)
            self.assertEqual(current['before'],'open')
            self.assertEqual(current['after'],'open')
        self.assertEqual(self.status['acceptance_specs'],self.baseline['acceptance_specs'])
        self.assertEqual(self.status['counts']['native_l4'],0)
        self.assertEqual(self.status['counts']['closed_in_round95'],0)

    def test_all_obligations_and_theorem_links(self):
        self.assertEqual(len(self.status['major_obligations']),32)
        names={n['name'] for n in self.status['theorem_inventory']}
        plan,_,_=hosted.make_plan('round95-l4-contracts')
        self.assertEqual(set(plan['theorems']),names)
        self.assertEqual(len(names),57)
        self.assertEqual(set().union(*(set(o['round95_candidate_theorems']) for o in self.status['major_obligations'])),names)
        self.assertTrue(all(o['round95_remaining'] and o['after']=='open-for-l4' for o in self.status['major_obligations']))

    def test_native_candidate_status_not_promoted(self):
        for before,after in zip(self.baseline['native_functions'],self.status['native_functions'],strict=True):
            self.assertEqual({k:after[k] for k in before},before)
            self.assertEqual(after['native_refinement'],'open')
        self.assertEqual(sum(bool(n['round95_handwritten_model_theorems']) for n in self.status['native_functions']),7)

    def test_boundary_vectors_present(self):
        guards=json.loads(cases.build()[1])['cases']
        self.assertTrue(any(g['kind']=='rank_tree_corrupt_nested' for g in guards))
        self.assertTrue(any(g['kind']=='resample_loop' and g['expected']=='.weightOverflow' for g in guards))
        self.assertTrue(any(g['kind']=='supplied_tape' and g['expected'] is None for g in guards))
        self.assertTrue(any(g['kind']=='supplied_tape' and g['expected'] and g['expected'][0]>0 for g in guards))
        self.assertTrue(any(g['kind']=='mh_branch' and g['expected']=='.overflow' for g in guards))


if __name__=='__main__':
    unittest.main()

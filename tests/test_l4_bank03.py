"""Bank 03 coverage, incremental selection and compact dispatch regression checks."""
from collections import Counter
import re
import unittest
from tools import proof_batch as pb
from tools import proof_bank
from tools import proof_batch_resume as resume
from tools import l4_coverage

ROOT = pb.ROOT
DIR = ROOT / proof_bank.DIRECTORY


class L4Bank03Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.problems, _ = proof_bank.check()
        cls.bank = pb.read(DIR/'l4-bank-03-index.json')['problems']
        cls.mapping = pb.read(DIR/'l4-bank-03-obligations.json')['mapping']

    def test_scoped_targets_and_coverage(self):
        ids = {p['id'] for p in self.bank}
        self.assertEqual(len(ids), len(self.bank))
        self.assertEqual(set(self.mapping), ids)
        obligations = {r['id'] for r in pb.read(ROOT/'verification/obligations.json')['obligations']}
        for p in self.bank:
            self.assertEqual(p['target_level'], 'L4-prerequisite')
            self.assertTrue(self.mapping[p['id']])
            self.assertTrue(set(self.mapping[p['id']]) <= obligations)
        self.assertEqual(set(Counter(p['group'] for p in self.bank)),
                         set(pb.read(ROOT/'verification/l4-coverage.json')['groups']))
        for row in pb.read(ROOT/'verification/l4-workplan.json')['obligations']:
            self.assertEqual(set(row['bank03_candidates']),
                             {p for p, obs in self.mapping.items() if row['id'] in obs})
        self.assertEqual(l4_coverage.inspect()['native_l4_count'], 0)

    def test_prior_snapshot_preserved(self):
        previous = pb.read(DIR/'l4-bank-progress-04.json')
        state = pb.read(DIR/'l4-bank-progress-05.json')
        next_batch = pb.read(DIR/'l4-bank-next-05.json')
        self.assertEqual(previous, state)
        self.assertFalse(set(state['proved']) & set(self.mapping))
        self.assertEqual(next_batch['previously_proved'], len(previous['proved']))
        self.assertTrue(set(self.mapping) <= set(next_batch['unresolved_targets']))
        self.assertEqual(next_batch['state_sha256'], pb.digest(DIR/'l4-bank-progress-05.json'))
        self.assertEqual(pb.read(DIR/'l4-bank-attempt-history-05.json')['invalidated'], [])

    def test_ax_a_error_lemmas_are_actual_dependencies(self):
        for pid, dep in [('smc-normalized-l1', 'aad-error-finite-sum'),
                         ('smc-evidence-product-error', 'aad-error-mul'),
                         ('rmhmc-force-directional-error', 'aad-error-finite-sum'),
                         ('optimization-certified-curvature', 'aad-error-finite-sum'),
                         ('vi-batch-mean-error', 'aad-error-finite-sum')]:
            p = self.problems['bank3-'+pid]
            self.assertIn(dep, p['depends_on'])
            self.assertIn(self.problems[dep]['module'], p['imports'])

    def test_current_plan_resolves_all_selected_dependencies(self):
        plan = resume.make_plan()
        selected = set(plan['selected'])
        self.assertTrue(set(self.mapping) <= selected | set(plan['prior']))
        assignment = {}
        for shard in plan['shards']:
            for pid in shard['problems']:
                self.assertNotIn(pid, assignment)
                assignment[pid] = shard['id']
        self.assertEqual(set(assignment), selected)
        for pid in selected:
            for dep in self.problems[pid]['depends_on']:
                self.assertIn(dep, selected)
                self.assertEqual(assignment[pid], assignment[dep])


class CompactDispatchTests(unittest.TestCase):
    def test_one_manual_input_and_all_advanced_call_inputs(self):
        workflow = (ROOT/'.github/workflows/proof-batch.yml').read_text()
        dispatch = workflow.split('  workflow_dispatch:\n', 1)[1].split('  workflow_call:\n', 1)[0]
        reusable = workflow.split('  workflow_call:\n', 1)[1].split('\npermissions:', 1)[0]
        self.assertEqual(re.findall(r'^      ([a-z_]+):$', dispatch, re.M), ['manifest'])
        self.assertEqual(set(re.findall(r'^      ([a-z_]+):$', reusable, re.M)),
                         {'manifest','progress','only','shards','budget_minutes','cleanup_shards','force'})
        self.assertIn('default: current', dispatch)
        self.assertIn("SHARDS: ${{ inputs.shards || '16' }}", workflow)
        self.assertEqual(workflow.count("BUDGET: ${{ inputs.budget_minutes || '180' }}"), 2)
        self.assertIn('FORCE: ${{ inputs.force || false }}', workflow)
        self.assertIn("CLEANUP: ${{ toJSON(inputs.cleanup_shards) != 'false' }}", workflow)
        self.assertIn("PROGRESS: ${{ inputs.progress || '' }}", workflow)


if __name__ == '__main__':
    unittest.main()

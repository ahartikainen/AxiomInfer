"""Check portable AAD source provenance and the whole-library work plan.

These are catalogue/provenance checks, not a substitute for kernel auditing
or for an actual native dependency/refinement proof.
"""
from collections import Counter
import re
import unittest

from tools import l4_coverage
from tools import proof_bank
from tools import proof_batch as pb
from tools import proof_batch_resume as resume


ROOT = pb.ROOT
DIR = ROOT / proof_bank.DIRECTORY
HEX40 = re.compile(r'[0-9a-f]{40}\Z')
HEX64 = re.compile(r'[0-9a-f]{64}\Z')


class L4Bank02Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.problems, _ = proof_bank.check()
        cls.bank = pb.read(DIR/'l4-bank-02-index.json')['problems']
        cls.provenance = pb.read(DIR/'l4-bank-02-aad-provenance.json')
        cls.mapping = pb.read(DIR/'l4-bank-02-obligations.json')['mapping']
        cls.reuse = pb.read(ROOT/'verification/axiomad-reuse.json')
        cls.workplan = pb.read(ROOT/'verification/l4-workplan.json')

    def test_exact_aad_source_replay(self):
        records = self.provenance['records']
        expected = {p['id'] for p in self.bank if p['origin'] == 'axiomad-actions-48660831170'}
        self.assertEqual(len(records), self.provenance['verified_portable_source_count'])
        self.assertEqual(len(records), len(expected))
        self.assertEqual({row['problem_id'] for row in records}, expected)
        self.assertRegex(self.provenance['source_archive_sha256'], HEX64)
        self.assertRegex(self.provenance['source_commit'], HEX40)
        for row in records:
            with self.subTest(problem=row['problem_id']):
                problem = self.problems[row['problem_id']]
                self.assertEqual(row['aad_commit'], self.provenance['source_commit'])
                self.assertEqual(problem['rendered']['aad-winner']['sha256'], row['source_sha256'])
                self.assertEqual(problem['theorems'], row['theorems'])
                self.assertEqual(set(row['theorem_type_sha256']), set(problem['theorems']))
                self.assertTrue(all(HEX64.fullmatch(h) for h in row['theorem_type_sha256'].values()))
                self.assertEqual(set(row['axioms']), set(problem['theorems']))
                self.assertTrue(all(set(axioms) <= pb.ALLOWED for axioms in row['axioms'].values()))
                self.assertTrue(problem['imports'])
                self.assertTrue(all(x.startswith('Mathlib.') for x in problem['imports']))
                self.assertEqual(problem['depends_on'], [])
                self.assertEqual(problem['target_level'], 'L4-prerequisite')

    def test_aad_toolchain_matches_recorded_infer_baseline(self):
        mathlib = next(p['rev'] for p in pb.read(ROOT/'lake-manifest.json')['packages'] if p['name']=='mathlib')
        for row in self.provenance['records']:
            self.assertEqual(row['toolchain']['mathlib'], mathlib)
            self.assertIn(pb.LEAN_REV, row['toolchain']['lean'])
        self.assertEqual(self.reuse['evidence']['commit'], self.provenance['source_commit'])
        self.assertEqual(self.reuse['evidence']['sha256'], self.provenance['source_archive_sha256'])

    def test_bank02_does_not_import_external_successes_into_ledger(self):
        prior = pb.read(DIR/'l4-bank-progress-01.json')
        current = pb.read(DIR/'l4-bank-progress-02.json')
        self.assertEqual(prior, current)
        self.assertFalse(set(current['proved']) & set(self.mapping))
        descriptor = pb.read(DIR/'l4-bank-next-02.json')
        self.assertEqual(descriptor['state_sha256'], pb.digest(DIR/'l4-bank-progress-02.json'))
        self.assertEqual(descriptor['previously_proved'], len(prior['proved']))
        self.assertTrue(set(self.mapping) <= set(descriptor['unresolved_targets']))
        history = pb.read(DIR/'l4-bank-attempt-history-02.json')
        self.assertEqual(history['evidence'], [])
        self.assertFalse(history['invalidated'])

    def test_every_obligation_has_explicit_next_work(self):
        source = pb.read(ROOT/'verification/obligations.json')['obligations']
        actual = {r['id']: r for r in source}
        work = {r['id']: r for r in self.workplan['obligations']}
        self.assertEqual(len(work), len(source))
        self.assertEqual(set(actual), set(work))
        self.assertEqual(set(self.mapping), {p['id'] for p in self.bank})
        mapped = {obligation for ids in self.mapping.values() for obligation in ids}
        self.assertEqual(mapped, set(actual)-{'B02'})
        for pid, obs in self.mapping.items():
            self.assertTrue(obs)
            self.assertTrue(set(obs) <= set(actual))
        for id, row in work.items():
            self.assertEqual(row['baseline_status'], actual[id]['status'])
            self.assertEqual(row['target'], actual[id]['goal'])
            self.assertTrue(row['next_work'])
            self.assertTrue(row['not_closed_by_candidate_success'])
            self.assertEqual(set(row['bank02_candidates']), {p for p, ids in self.mapping.items() if id in ids})
            self.assertEqual(row['status'], 'blocked-on-native-and-measurement' if id=='B02' else 'open-for-l4')

    def test_provider_inventory_not_a_native_certificate(self):
        self.assertEqual(self.reuse['status'], 'unbound-planning-only')
        self.assertEqual(self.reuse['provider_backend_initial_target'], 'cpuSerial')
        self.assertRegex(self.reuse['evidence']['verification_context_sha256'], HEX64)
        actual = {row['id'] for row in self.workplan['obligations']}
        caps = {g['id']:g for g in self.reuse['capabilities']}
        for g in caps.values():
            self.assertEqual(g['status'], 'unbound')
            self.assertTrue(g['required_adapter_work'])
            self.assertTrue(set(g['obligations']) <= actual)
            for path, obj in g['source_candidates'].items():
                self.assertTrue(path.endswith(('.lean','.rs','.toml','.lock')))
                self.assertRegex(obj['blob'], HEX40)
        for row in self.workplan['obligations']:
            self.assertEqual(set(row['aad_capability_candidates']), {g for g,c in caps.items() if row['id'] in c['obligations']})
        result = l4_coverage.inspect()
        self.assertEqual(result['native_l4_count'], 0)
        self.assertEqual(result['baseline_levels'], {'L0':4,'L3':59})

    def test_new_bank_covers_all_registered_groups(self):
        registered = set(pb.read(ROOT/'verification/l4-coverage.json')['groups'])
        counts = Counter(p['group'] for p in self.bank)
        self.assertEqual(set(counts), registered)
        self.assertTrue(all(n>0 for n in counts.values()))
        # At this point no native source can be supplied by a theorem template.
        self.assertTrue(all(p['target_level']=='L4-prerequisite' for p in self.bank))

    def test_portable_lemmas_used_in_actual_inference_candidate_statements(self):
        for name, dependency in [('provider-gradient-directional-error','aad-error-finite-sum'),
                                 ('provider-hvp-directional-error','aad-error-finite-sum'),
                                 ('numerical-energy-error','aad-error-mul'),
                                 ('vi-affine-scale-error','aad-error-mul'),
                                 ('rmhmc-implicit-residual-error','aad-bank2-inverse-residual'),
                                 ('rmhmc-force-cast-error','aad-error-round-compose')]:
            problem = self.problems['bank2-'+name]
            self.assertIn(dependency, problem['depends_on'])
            self.assertIn(self.problems[dependency]['module'], problem['imports'])


if __name__ == '__main__':
    unittest.main()

"""Fail-closed review of the original deferred acceptance vectors."""
import unittest
from copy import deepcopy
from pathlib import Path
import tempfile
import shutil
import json
from tools import hosted_pre_rust as hosted
from tools import review_acceptance as review
from tools import beta_reference_cases as beta
from fractions import Fraction as F


class AcceptanceReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        reg=hosted.pre.check()
        cls.plans={s:hosted.make_plan(s,reg)[0] for s in hosted.SUITES}
        cls.good={s:{'status':'passed','passed_ids':[i for sh in p['shards'] for i in sh['case_ids']],
                     'checked_names':p['theorems']} for s,p in cls.plans.items()}

    def test_exact_inventory_and_scoped_only(self):
        r=review.evaluate(self.plans,self.good)
        self.assertEqual(len(r['cases']),26)
        self.assertEqual(r['counts']['frozen_vector_ready_for_independent_review'],3)
        self.assertFalse(r['ready_for_full_rust'])
        self.assertTrue(all(not x['certification_closed'] for x in r['cases']))

    def test_missing_one_case_or_proof_blocks_review(self):
        good=deepcopy(self.good)
        good['round83']['passed_ids'].pop()
        good['round85']['checked_names'].remove('AxiomInfer.PreRustReference.oracle_empty')
        r={x['id']:x for x in review.evaluate(self.plans,good)['cases']}
        for k in ('complete-smc-finite-hmm-law','model-oracles-zero-dimensional'):
            self.assertEqual(r[k]['status'],'linked_evidence_incomplete')

    def test_invalid_receipt_cannot_count_ids(self):
        good=deepcopy(self.good)
        good['round84']['status']='missing_or_invalid'
        r={x['id']:x for x in review.evaluate(self.plans,good)['cases']}
        self.assertEqual(r['complete-vi-analytic-full-fit']['status'],'linked_evidence_incomplete')
        self.assertEqual(r['complete-vi-analytic-full-fit']['evidence'][0]['passing_cases'],0)

    def test_changed_frozen_spec_or_fake_case_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            for path in (review.SPEC,review.MANIFEST):
                (root/path).parent.mkdir(parents=True,exist_ok=True)
                shutil.copy(review.ROOT/path,root/path)
            m=json.loads((root/review.MANIFEST).read_text())
            m['cases'][0]['evidence'][0]['case_ids'].append('invented-999')
            (root/review.MANIFEST).write_text(json.dumps(m))
            with self.assertRaisesRegex(ValueError,'invalid evidence link'):
                review.validate(self.plans,root)
            shutil.copy(review.ROOT/review.MANIFEST,root/review.MANIFEST)
            s=json.loads((root/review.SPEC).read_text());s['cases'][0]['expected']='changed'
            (root/review.SPEC).write_text(json.dumps(s))
            with self.assertRaisesRegex(ValueError,'changed acceptance specification'):
                review.validate(self.plans,root)

    def test_beta_oracle_and_frozen_fixture(self):
        self.assertEqual(beta.moment(8,5)/beta.moment(1,2),F(2,3003))
        code,data=beta.build()
        self.assertEqual((beta.ROOT/beta.TEST).read_text(),code)
        self.assertEqual((beta.ROOT/beta.DATA).read_text(),data)
        self.assertEqual(len(json.loads(data)['cases']),137)

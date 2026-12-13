import json
import unittest
from fractions import Fraction as F
from tools import round86_cases as c
from tools import audit_pre_rust as pre
from tools.replay_registered_subset import subset


class Round86Tests(unittest.TestCase):
    def test_fixtures_and_acceptance_links(self):
        code,data=c.build();self.assertEqual(c.TEST.read_text(),code);self.assertEqual(c.DATA.read_text(),data)
        rows=json.loads(data)['cases'];self.assertEqual(len(rows),len({x['id'] for x in rows}));self.assertEqual(len(rows),code.count('\n#guard '))
        reg=pre.check(c.ROOT);self.assertTrue(all(set(x['related_acceptance'])<=set(reg['deferred_case_ids']) for x in rows))
        self.assertEqual(reg['open_pre_rust_gates'],126);self.assertEqual(reg['deferred_case_count'],26);self.assertFalse(reg['ready_for_full_rust'])

    def test_independent_partition_rank_balance(self):
        for h in (F(1,4),F(1,2),F(1)):
            for depth in range(4):
                xs=c.orbit((F(-1),F(1)),h,depth)
                for cap in (F(1,2),F(1),F(4)):
                    labels=c.partition(xs,cap)
                    for kind in range(3):
                        ws=c.weights(xs,cap,kind);ranks=[c.rank_table(c.row(labels,ws,i)) for i in range(len(xs))]
                        def mass(i,j):return F(ranks[i].count(j),len(ranks[i])) if ranks[i] else F(0)
                        for i,w in enumerate(ws):
                            if w:self.assertEqual(sum(mass(i,j) for j in range(len(xs))),1)
                            for j,v in enumerate(ws):self.assertEqual(w*mass(i,j),v*mass(j,i))

    def test_registered_subset_exact(self):
        src=(c.ROOT/'tests/pre_rust/VIRun.lean').read_text()
        selected=['virun-001','virun-002','virun-009','virun-010']
        ids,code=subset(src,selected);self.assertEqual(ids,selected)
        guards=code.splitlines();self.assertEqual(sum(l.startswith('#guard ') for l in guards),4)
        self.assertTrue(all(l in src.splitlines() for l in guards))
        with self.assertRaises(ValueError):subset(src,['virun-999'])
        with self.assertRaises(ValueError):subset(src,['virun-001','virun-001'])

    def test_boundary_sign_bracket(self):
        h=((1,0),(0,-1));x=(F(0),F(1));d=x;r=F(1,4);u=F(2)
        b=c.boundary_oracle(h,(0,0),x,x,d,r,u,F(1,256),16)
        self.assertIsNotNone(b);p,lo,hi,neg=b;self.assertTrue(neg);self.assertLessEqual(lo**2,r);self.assertGreater(hi**2,r);self.assertEqual(hi-lo,u/2**16)
        self.assertIsNone(c.boundary_oracle(h,(0,0),x,x,d,r,u,F(1,256),0))


if __name__=='__main__':unittest.main()

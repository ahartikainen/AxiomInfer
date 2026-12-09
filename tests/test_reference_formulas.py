"""Independent formula checks. They do NOT execute or certify Lean proofs."""
from fractions import Fraction as F
from itertools import product, permutations
from decimal import Decimal, localcontext
import unittest


def mh(w,q):
    rows=[]
    for x in range(len(w)):
        row=[]
        for y in range(len(w)):
            a=w[x]*q[x][y]
            b=w[y]*q[y][x]
            row.append(F(0) if x==y or a==0 else q[x][y]*min(F(1),b/a))
        row[x]=1-sum(row)
        rows.append(row)
    return rows


def leapfrog(z,g,v):
    q,p=z
    p+=g(q)
    q+=v(p)
    p+=g(q)
    return q,p


def flip(z):
    return z[0],-z[1]


def integrate(z,g,v,n):
    for _ in range(n):
        z=leapfrog(z,g,v)
    return z


class ReferenceChecks(unittest.TestCase):
    def test_finite_mh_asymmetric_zero_support(self):
        rows=[tuple(F(x,3) for x in row) for row in product(range(4),repeat=3) if sum(row)==3]
        count=0
        for w in product(range(3),repeat=3):
            if not any(w): continue
            for q in product(rows,repeat=3):
                k=mh(w,q)
                self.assertTrue(all(sum(row)==1 and min(row)>=0 for row in k))
                for x,y in product(range(3),repeat=2):
                    self.assertEqual(w[x]*k[x][y],w[y]*k[y][x])
                for y in range(3):
                    self.assertEqual(sum(w[x]*k[x][y] for x in range(3)),w[y])
                count+=1
        self.assertEqual(count,26000)

    def test_hmc_involutive(self):
        g=lambda q:-F(1,7)*q*q*q
        v=lambda p:F(1,5)*p
        # Keep rational growth manageable with this nonlinear kick.
        for q,p,n in product(range(-2,3),range(-2,3),range(4)):
            z=(F(q),F(p))
            f=lambda x:flip(integrate(x,g,v,n))
            self.assertEqual(f(f(z)),z)

    def test_cached_trajectory_exact_and_count(self):
        # Instrument the actual Python oracle calls independently of the Lean count model.
        for q,p,n,eps in product(range(-2,3),range(-2,3),range(4),[F(-1,7),F(0),F(1,7)]):
            g=lambda x: -eps*x*x*x
            v=lambda x: 2*eps*x
            z=(F(q),F(p))
            calls=[]
            def oracle(x):
                calls.append(x)
                return g(x)
            pos,mom=z
            cache=oracle(pos)
            for _ in range(n):
                half=mom+cache
                pos=pos+v(half)
                cache=oracle(pos)
                mom=half+cache
            self.assertEqual((pos,mom),integrate(z,g,v,n))
            self.assertEqual(cache,g(pos))
            self.assertEqual(len(calls),n+1)

    def test_involutive_flux_with_zero_support(self):
        # Pairwise deterministic proposals, including a zero-weight endpoint.
        for a,b in product(range(8),repeat=2):
            if a+b==0: continue
            w=[F(a,a+b),F(b,a+b)]
            # The arbitrary zero-support transition convention has zero flux.
            accept=[min(F(1),w[1-i]/w[i]) if w[i] else F(1) for i in range(2)]
            k=[[1-accept[0],accept[0]],[accept[1],1-accept[1]]]
            self.assertEqual(w[0]*k[0][1],min(w))
            self.assertEqual(w[1]*k[1][0],min(w))
            for j in range(2):
                self.assertEqual(sum(w[i]*k[i][j] for i in range(2)),w[j])

    def test_tree_merge(self):
        for left,right in product(range(1,8),range(8)):
            for item in range(left+1):
                self.assertEqual(F(left,left+right)*F(item,left),F(item,left+right))
            self.assertEqual(F(left,left+right)+F(right,left+right),1)

    def test_certified_intervals(self):
        for lo,hi,rl,rh in product(range(-3,4),repeat=4):
            if lo>hi or rl>rh: continue
            for x,y in product(range(lo,hi+1),range(rl,rh+1)):
                if hi<=rl: self.assertLessEqual(x,y)
                elif rh<lo: self.assertGreater(x,y)

    def test_schedule(self):
        x=[0,5,20,50]; r=[7,11,13,17]
        expected=[x[i]*2+r[i] for i in range(4)]
        for order in permutations(range(4)):
            actual=[None]*4
            for i in order: actual[i]=x[i]*2+r[i]
            self.assertEqual(actual,expected)

    def test_smc_and_elbo(self):
        for w in product(range(4),repeat=3):
            if not sum(w): continue
            q=[F(x,sum(w)) for x in w]; f=[F(-3),F(2),F(8)]
            self.assertEqual(sum(q),1)
            self.assertEqual(sum(a*b for a,b in zip(q,f)),sum(a*b for a,b in zip(w,f))/sum(w))
            log_joint=[F(1),F(-2),F(4)]; log_q=[F(3),F(-1),F(-5)]; z=F(11,7)
            elbo=sum(a*(b-c) for a,b,c in zip(q,log_joint,log_q))
            kl=sum(a*(c-b+z) for a,b,c in zip(q,log_joint,log_q))
            self.assertEqual(elbo+kl,z)

    def test_softabs_positive(self):
        with localcontext() as ctx:
            ctx.prec=70
            for alpha,x in product(['0.01','1','10'],['-100','-1','-1e-20','0','1e-20','1','100']):
                a,l=Decimal(alpha),Decimal(x)
                e=(2*a*l).exp()
                s=1/a if l==0 else l*(e+1)/(e-1)
                self.assertGreater(s,0)


if __name__=='__main__': unittest.main()

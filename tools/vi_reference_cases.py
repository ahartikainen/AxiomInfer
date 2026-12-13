#!/usr/bin/env python3
"""Independent exact two-dimensional VI oracle and deterministic guards.

The polynomial gradient uses exact Richardson extrapolation of symmetric
finite differences (degree at most four), not the Lean gradient formulas.
The Gaussian oracle reads the frozen precision/mean from the registry.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TEST = Path('tests/round84/VI.lean')
DATA = Path('verification/round84/vi-fixtures.json')


def q(x):
    x = F(x)
    return f'({x.numerator} : ℚ)' if x.denominator == 1 else f'(({x.numerator} : ℚ)/{x.denominator})'


def ls(xs, render=q):
    return '[' + ','.join(map(render, xs)) + ']'


def params(s):
    return '⟨'+','.join(map(q,s))+'⟩'


def pair(e):
    return '⟨'+','.join(map(q,e))+'⟩'


def state(s):
    return f'⟨{params(s[0])},{s[1]}⟩'


def job(j):
    address,eta,noise,tol,bits=j
    return f'⟨{address},{q(eta)},{ls(noise,pair)},{q(tol)},{ls(bits,str)}⟩'


def encode(x):
    if isinstance(x,F): return str(x)
    if isinstance(x,(tuple,list)): return [encode(y) for y in x]
    if isinstance(x,dict): return {k:encode(v) for k,v in x.items()}
    return x


def models(root=ROOT):
    frozen={m['id']:m for m in json.loads((root/'verification/pre-rust/models.json').read_text())['models']}
    return frozen['gaussian_correlated_2d'], frozen['coupled_quartic_2d']


def density(m,z,registry):
    x,y=z
    if m=='correlatedGaussian':
        target=registry[0]
        d=[v-F(mu) for v,mu in zip(z,target['mean'],strict=True)]
        return -sum(d[i]*F(target['precision'][i][j])*d[j] for i in range(2) for j in range(2))/2
    if m=='coupledQuartic':
        return -(x**4/4+y*y/2+x*y/2)
    raise ValueError(m)


def transform(s,e):
    # Matrix-vector multiply, independent from the Lean affine definition.
    loc=s[:2]; a,b,c=s[2:]; L=((a,F(0)),(b,c))
    return tuple(mu+sum(v*u for v,u in zip(row,e,strict=True)) for mu,row in zip(loc,L,strict=True))


def exact_poly_derivative(fn):
    # A quartic polynomial has a symmetric difference containing only its
    # first and third derivative terms; Richardson cancels the cubic term.
    return (8*(fn(F(1,2))-fn(F(-1,2)))-(fn(F(1))-fn(F(-1))))/6


def path_grad(m,f,s,e,registry):
    def poly(t,i):
        z=list(s);z[i]+=t
        return density(m,transform(z,e),registry)
    g=[exact_poly_derivative(lambda t:poly(t,i)) for i in range(5)]
    g[2]+=1/s[2];g[4]+=1/s[4]
    if f=='meanField':g[3]=F(0)
    return tuple(g)


def batch_grad(m,f,s,es,registry):
    if not es:return (F(0),)*5
    return tuple(sum(col)/len(es) for col in zip(*(path_grad(m,f,s,e,registry) for e in es),strict=True))


def energy(m,s,es,registry):
    return sum((density(m,transform(s,e),registry) for e in es),F(0))/len(es)


def cov(s):
    a,b,c=s[2:];L=((a,F(0)),(b,c))
    return tuple(sum(x*y for x,y in zip(L[i],L[j],strict=True)) for i,j in [(0,0),(0,1),(1,1)])


def gap_upper(f,s,registry):
    # Gaussian energy at the optimum is -1. det(C*) is 1/5 (full)
    # or 1/6 (mean field). Compute actual covariance by matrix products.
    a,b,c=cov(s);d=a*c-b*b
    opt=F(1,5) if f=='fullRank' else F(1,6)
    return -1-energy('correlatedGaussian',s,SIGNS,registry)+(opt/d-1)/2


def valid(f,s):
    return s[2]>0 and s[4]>0 and (f=='fullRank' or s[3]==0)


def propose(g,p):
    den=2**p
    return tuple(F((v*den).__floor__(),den) for v in g)


def step_oracle(m,f,s,j,registry):
    z,cursor=s;address,eta,es,tol,bits=j
    if not valid(f,z) or address!=cursor or eta<=0 or tol<0 or not es:
        return ('invalid',)
    exact=batch_grad(m,f,z,es,registry)
    for p in bits:
        if p>256:continue
        g=propose(exact,p)
        if any(abs(a-b)>tol for a,b in zip(g,exact,strict=True)):continue
        out=tuple(a+eta*b for a,b in zip(z,g,strict=True))
        return ('ok',(out,cursor+1),p) if valid(f,out) else ('outside',)
    return ('unresolved',)


def run_oracle(m,f,s,js,registry):
    if not valid(f,s[0]):return ('invalid',)
    for j in js:
        res=step_oracle(m,f,s,j,registry)
        if res[0]!='ok':return res
        s=res[1]
    return ('ok',s)


def step_result(r):
    return f'.ok ⟨{state(r[1])},{r[2]}⟩' if r[0]=='ok' else f'.error .{r[0]}'


def run_result(r):
    return f'.ok {state(r[1])}' if r[0]=='ok' else f'.error .{r[0]}'


def p(*xs):return tuple(map(F,xs))
SIGNS=tuple(p(a,b) for a,b in [(-1,-1),(-1,1),(1,-1),(1,1)])
ASYM=tuple(p(a,b) for a,b in [('1/3','-2/5'),('3/4','1/2'),(-1,2),(0,'1/7'),('1/8',-1),('5/6','2/3'),(-2,0),(1,-1)])


def build(root=ROOT):
    registry=models(root)
    assert tuple(registry[0]['mean'])==(1,-2) and registry[0]['precision']==[[2,1],[1,3]]
    for target,m in [('correlatedGaussian',registry[0]),('coupledQuartic',registry[1])]:
        assert density(target,tuple(map(F,m['position'])),registry)==F(m['expected']['unnormalized_log_density'])
    cases=[]
    code=['import AxiomInferVIReference.Runner','', '-- Generated by tools/vi_reference_cases.py; do not edit.',
          'namespace AxiomInfer.VIReference.Tests','open AxiomInfer.VIReference','set_option maxRecDepth 4096',
          'set_option maxHeartbeats 4000000','',
          'def repeated (n start : Nat) (eta tol : ℚ) (bits : List Nat) (es : List (ℚ × ℚ)) : List Job :=',
          '  (List.range n).map (fun i => ⟨start+i,eta,es,tol,bits⟩)','']
    def add(kind,inputs,expected,expr):
        ident=f'vi84-{len(cases)+1:04d}';cases.append({'id':ident,'kind':kind,'input':encode(inputs),'expected':encode(expected)})
        code.extend([f'-- {ident}: {kind}',f'#guard {expr}'])
    starts=[p(0,0,1,0,1),p('3/2',-3,'1/2',0,'3/4'),p(-2,1,'5/4',0,'2/3')]
    full=[p(0,0,1,'-1/4',1),p('3/2',-3,'1/2','1/3','3/4'),p(-2,1,'5/4','-1/3','2/3')]
    for m in ['correlatedGaussian','coupledQuartic']:
        for f,ss in [('meanField',starts),('fullRank',full)]:
            for s in ss:
                for e in [p(0,0),p('1/3','-2/5'),p(-1,2),p(1,-1)]:
                    g=path_grad(m,f,s,e,registry);inp=[m,f,s,e]
                    add('pathwise',inp,g,f'pathwise .{m} .{f} {params(s)} {pair(e)} = {params(g)}')
                    lg=list(g);lg[2]*=s[2];lg[4]*=s[4]
                    add('log_coordinate_gradient',inp,lg,f'logDiagonalGradient (pathwise .{m} .{f} {params(s)} {pair(e)}) {params(s)} = {params(lg)}')
                for es in [ASYM[:1],SIGNS,ASYM]:
                    g=batch_grad(m,f,s,es,registry);u=energy(m,s,es,registry)
                    add('batch_gradient',[m,f,s,es],g,f'batchGrad .{m} .{f} {params(s)} {ls(es,pair)} = {params(g)}')
                    add('batch_energy',[m,s,es],u,f'batchEnergy .{m} {params(s)} {ls(es,pair)} = {q(u)}')
                v=cov(s)
                add('covariance',s,v,f'covariance ({params(s)} : Params ℚ) = ⟨{q(v[0])},{q(v[1])},{q(v[2])}⟩')
                st=(s,3)
                for es,tol,bits,eta in [(ASYM[:1],F(1,256),[0,4,8,12],F(1,32)),(ASYM,F(1,4096),[2,8,16],F(1,64)),
                    (ASYM,F(0),[0,2,4],F(1,16)),([],F(1,16),[16],F(1,8)),(SIGNS,F(1,256),[257,12],F(1,32))]:
                    j=(3,eta,es,tol,bits);r=step_oracle(m,f,st,j,registry)
                    add('step',[m,f,st,j],r,f'step .{m} .{f} {state(st)} {job(j)} = {step_result(r)}')
    for s in [p(0,0,1,0,1),p(0,0,0,0,1),p(0,0,1,0,-1),p(0,0,1,1,1)]:
        st=(s,3)
        for j in [(2,F(1,8),SIGNS,F(1,16),[8]),(3,F(-1),SIGNS,F(1,16),[8]),(3,F(1,8),SIGNS,F(-1),[8]),
                  (3,F(1,8),SIGNS,F(1,16),[]),(3,F(10),SIGNS,F(1,16),[8])]:
            r=step_oracle('correlatedGaussian','meanField',st,j,registry)
            add('invalid_or_unresolved_or_outside',[st,j],r,f'step .correlatedGaussian .meanField {state(st)} {job(j)} = {step_result(r)}')
        r=run_oracle('correlatedGaussian','meanField',st,[],registry)
        add('empty_run',st,r,f'run .correlatedGaussian .meanField {state(st)} [] = {run_result(r)}')
    for v in [p(1,'-1/3','2/3','-5/7',0),p('-7/3','2/5',0,1,-1)]:
        for tol,ps in [(F(0),[0,4,8]),(F(1,32),[0,2,4,8]),(F(1,32),[257,8,4]),(F(-1),[16]),(F(1,32),[])]:
            r=next(((k,propose(v,k)) for k in ps if k<=256 and all(abs(x-y)<=tol for x,y in zip(propose(v,k),v,strict=True))),None)
            out='none' if r is None else f'some ({r[0]},{params(r[1])})'
            add('first_certificate',[v,tol,ps],r,f'certify {params(v)} {q(tol)} {ls(ps,str)} = {out}')
    # Real repeated fits with complete four-point moment-matching batches.
    for f,ss in [('meanField',starts),('fullRank',full)]:
        for s in ss:
            st=(s,0);eta=F(1,8);tol=F(1,2**20);bits=[4,8,16,24]
            for n in [1,8,128]:
                js=[(i,eta,SIGNS,tol,bits) for i in range(n)]
                r=run_oracle('correlatedGaussian',f,st,js,registry);assert r[0]=='ok'
                e=f'run .correlatedGaussian .{f} {state(st)} (repeated {n} 0 {q(eta)} {q(tol)} {ls(bits,str)} signs)'
                add('gaussian_fit',[f,st,n,eta,tol,bits],r,f'{e} = {run_result(r)}')
                if n==128:
                    fitted=r[1][0];gap=gap_upper(f,fitted,registry)
                    target=(F(1,2),F(0),F(1,3)) if f=='meanField' else tuple(map(F,[registry[0]['expected']['covariance'][0][0],registry[0]['expected']['covariance'][0][1],registry[0]['expected']['covariance'][1][1]]))
                    assert max(abs(fitted[i]-F(registry[0]['mean'][i])) for i in range(2))<F(1,100000)
                    assert max(abs(a-b) for a,b in zip(cov(fitted),target,strict=True))<F(1,100000)
                    assert 0<=gap<F(1,100000000),gap
                    add('gaussian_fit_gap',[f,st,n],gap,f'gaussianGapUpper .{f} ({params(fitted)} : Params ℚ) = {q(gap)}')
                    add('gaussian_fit_tolerance',[f,st,n],{'mean_error_lt':F(1,100000),'covariance_error_lt':F(1,100000),'objective_gap_upper_lt':F(1,100000000)},
                        f'({e}).toOption.any (fun t => decide (gaussianGapUpper .{f} t.params < {q(F(1,100000000))}))')
    for f,s in [('meanField',starts[0]),('fullRank',full[0])]:
        st=(s,9);eta=F(1,64);tol=F(1,65536);bits=[0,4,8,20]
        js=[(9+i,eta,ASYM if i%2 else ASYM[:1],tol,bits) for i in range(8)]
        for n in [0,1,3,8]:
            r=run_oracle('coupledQuartic',f,st,js[:n],registry)
            add('nonlinear_run',[f,st,js[:n]],r,f'run .coupledQuartic .{f} {state(st)} {ls(js[:n],job)} = {run_result(r)}')
        allr=run_oracle('coupledQuartic',f,st,js,registry);assert allr[0]=='ok'
        for cut in [0,1,4,8]:
            pre=run_oracle('coupledQuartic',f,st,js[:cut],registry);assert pre[0]=='ok'
            r=run_oracle('coupledQuartic',f,pre[1],js[cut:],registry);assert r==allr
            add('nonlinear_resume',[f,pre[1],js[cut:]],r,f'run .coupledQuartic .{f} {state(pre[1])} {ls(js[cut:],job)} = {run_result(r)}')
        for bad in [(12,eta,[],tol,bits),(12,eta,ASYM,F(0),[0]),(13,eta,ASYM,tol,bits)]:
            seq=js[:3]+[bad]+js[4:];r=run_oracle('coupledQuartic',f,st,seq,registry);assert r[0]!='ok'
            add('failed_prefix_atomic',[f,st,seq],r,f'run .coupledQuartic .{f} {state(st)} {ls(seq,job)} = {run_result(r)}')
    code.extend(['','end AxiomInfer.VIReference.Tests',''])
    data={'schema_version':1,'round':84,'reference_only':True,'parameterization':'positive Cholesky diagonal, not log-coordinate updates',
          'oracle':'exact rational polynomial Richardson derivative; Gaussian frozen precision matrix; exact dyadic rounding', 'cases':cases}
    return '\n'.join(code),json.dumps(data,indent=2,sort_keys=True)+'\n'


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=['generate','check']);a=p.parse_args()
    code,data=build()
    for path,content in [(TEST,code),(DATA,data)]:
        if a.mode=='generate':(ROOT/path).write_text(content,encoding='utf-8')
        elif (ROOT/path).read_text(encoding='utf-8')!=content:raise SystemExit(f'fixture drift: {path}')
    print(len(json.loads(data)['cases']),'cases')


if __name__=='__main__':main()

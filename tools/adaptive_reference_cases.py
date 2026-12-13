"""Independent exact matrix, Taylor-interval and batch-statistics oracles."""
from fractions import Fraction as F
from math import ceil, factorial, floor
import json
from .consolidated_reference_cases import ROOT, q, ls, bl, phase, mv

TEST = ROOT/'tests/round85/Adaptive.lean'
DATA = ROOT/'verification/round85/adaptive-fixtures.json'


def exp_mid(x, terms=12, parts=4, bits=10, tol=F(1,128)):
    if not (0 < terms <= 128 and 0 < parts <= 128 and 0 <= bits <= 128 and tol > 0):
        return None
    z = F(x)/parts
    if abs(z)>1: return None
    p = sum((z**k/F(factorial(k)) for k in range(terms)), F(0))
    r = abs(z)**terms*F(terms+1,factorial(terms)*terms)
    a,b = p-r,p+r
    lo=hi=F(1)
    for _ in range(parts):
        corners=[lo*a,lo*b,hi*a,hi*b]
        lo,hi=min(corners),max(corners)
    grid=2**bits
    lo,hi=F(floor(lo*grid),grid),F(ceil(hi*grid),grid)
    return (lo+hi)/2 if lo>0 and hi-lo<=2*tol else None


def mass_matrix(z,h,m):
    a=1-h*h/(2*m)
    return mv(((a,h/m),(-h+h**3/(4*m),a)),z)


def run(q0,gains,tape,n):
    pos=F(q0); mass=F(1); hbar=F(0); log=avg=F(-2); accepted=0
    window=[]; prod=[]; t=0
    for k in range(n):
        if k>=len(tape): return None
        p,u=tape[k]
        if u>=0: return None
        h=exp_mid(log if k<len(gains) else avg)
        if h is None: return None
        z=(pos,p)
        for _ in range(2): z=mass_matrix(z,h,mass)
        delta=(z[0]**2+z[1]**2/mass-pos**2-p**2/mass)/2
        a=F(1) if delta<=0 else exp_mid(-delta)
        if a is None: return None
        if u<=-delta: pos=z[0]; accepted+=1
        if k<len(gains):
            scale,w,close=gains[k]; t+=1
            hbar=((t+2)*hbar+F(4,5)-min(1,a))/(t+3)
            log=-2-scale*hbar; avg=(1-w)*avg+w*log
            window.append(pos)
            if close:
                if len(window)>=2:
                    mean=sum(window)/len(window)
                    mass=max(F(1,4),sum((x-mean)**2 for x in window)/(len(window)-1))
                window=[]
        else: prod.append(pos)
    count=len(window); mean=sum(window)/count if count else F(0)
    m2=sum(((x-mean)**2 for x in window),F(0))
    return n,pos,t,hbar,log,avg,count,mean,m2,mass,prod,accepted


def state(x):
    if x is None: return 'none'
    n,pos,t,h,log,avg,k,mean,m2,mass,prod,accepted=x
    return f'some ⟨⟨{n},[{q(pos)}],⟨{t},{q(h)},{q(log)},{q(avg)}⟩,[⟨{k},{q(mean)},{q(m2)}⟩],[{q(mass)}]⟩,{ls(prod,q)},{accepted}⟩'


def build():
    rows=[]
    code=['import AxiomInferPreRustReference.Adaptive','', 'namespace AxiomInfer.PreRustReference.Round85Adaptive',
          'def ident : WarmupReference.Identity := ⟨"standard_normal_1d","model-v1","data-v1",["q"],"rational-adaptive-hmc-v1","rational",16,1,2,"frozen"⟩',
          'def budget : ExpBudget := ⟨12,4,10,1/128⟩',
          'def config (g : List WarmupReference.Gain) : AdaptiveConfig := ⟨ident,⟨-2,[1],1/4,4/5,-2,3,g⟩,budget,2⟩',
          'def tape (xs : List (ℚ × ℚ)) : Source := fun a => if a.run == 1 && a.chain == 2 && a.lane == 0 then (xs[a.transition]?).bind (fun x => if a.purpose == 0 then some x.1 else if a.purpose == 1 then some x.2 else none) else none',
          'def execute (c : AdaptiveConfig) (xs : List (ℚ × ℚ)) (x : ℚ) (n : Nat) : Option AdaptiveState := (adaptiveStart c x).bind (fun s => adaptiveRun c (tape xs) s n)', '']
    def guard(suite,expr):
        name=f'round85-adaptive-{len(rows)+1:03}'
        rows.append({'id':name,'suite':suite,'guard':expr}); code.extend([f'-- {name}: {suite}', '#guard '+expr])
    for x in [F(-5),F(-4),F(-3),F(-2),F(-1,4),F(0),F(1,4),F(1),F(2),F(4),F(5)]:
        a=exp_mid(x); expected='none' if a is None else 'some '+q(a)
        guard('exp',f'approxExp budget {q(x)} == {expected}')
    for t,p,b,tol in [(0,4,10,F(1,128)),(12,0,10,F(1,128)),(12,4,129,F(1,128)),(12,4,10,F(0)),(1,4,10,F(1,128)),(12,4,1,F(1,128)),(12,4,16,F(1,65536))]:
        x=F(-2);a=exp_mid(x,t,p,b,tol)
        guard('exp-policy',f'approxExp ⟨{t},{p},{b},{q(tol)}⟩ {q(x)} == '+('none' if a is None else 'some '+q(a)))
    for z in [(F(2),F(-1)),(F(0),F(1,2))]:
        for m in [F(1,4),F(1),F(3)]:
            for h in [F(-1,4),F(1,8),F(1,2)]:
                guard('mass-matrix',f'massLeap {q(h)} {q(m)} {phase(z)} == {phase(mass_matrix(z,h,m))}')
    gains=[[],[(F(1),F(1,2),True)],[(F(1),F(1,2),False),(F(2),F(1,3),True)],[(F(1),F(1,2),True),(F(1),F(1,2),True)]]
    tapes=[[(F(1),F(-1)),(F(-1),F(-1,2)),(F(1,2),F(-1)),(F(-1,2),F(-1))],[(F(2),F(-1,10000000)),(F(0),F(-1)),(F(1,2),F(-1)),(F(1),F(-1,8))]]
    for i,gs in enumerate(gains):
        code.append(f'def c{i} : AdaptiveConfig := config '+ls(gs,lambda g:f'⟨{q(g[0])},{q(g[1])},{bl(g[2])}⟩'))
    for i,xs in enumerate(tapes):
        code.append(f'def t{i} : List (ℚ × ℚ) := '+ls(xs,lambda z:f'({q(z[0])},{q(z[1])})'))
    for i,gs in enumerate(gains):
        for j,xs in enumerate(tapes):
            for n in range(5):
                start=F(-1,4) if j==0 else F(0)
                guard('adaptive-run',f'execute c{i} t{j} {q(start)} {n} == {state(run(start,gs,xs,n))}')
    guard('failure','(execute c0 [] 0 1).isNone')
    guard('failure','(execute c0 [(1,0)] 0 1).isNone')
    guard('failure','(execute c0 [(1,1)] 0 1).isNone')
    guard('failure','(execute {c0 with leaps := 0} t0 0 0).isNone')
    guard('failure','(execute {c0 with identity := {ident with parameterOrder := ["wrong"]}} t0 0 0).isNone')
    guard('failure','(execute {c0 with exp := ⟨12,4,0,1/128⟩} t0 0 1).isNone')
    code.extend(['','end AxiomInfer.PreRustReference.Round85Adaptive',''])
    return '\n'.join(code),json.dumps({'round':85,'cases':rows},indent=2,sort_keys=True)+'\n'

if __name__=='__main__':
    code,data=build(); TEST.write_text(code,encoding='utf-8');DATA.write_text(data,encoding='utf-8')

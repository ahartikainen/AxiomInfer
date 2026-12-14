"""Independent Python big-integer oracle for the first native primitives.
The same frozen vectors are consumed by Lean and Rust; neither computes
its expectations from the other's implementation.
"""
from pathlib import Path
import json
from itertools import product

ROOT = Path(__file__).resolve().parents[1]
TEST = Path('tests/round93/NativeFoundation.lean')
DATA = Path('verification/round93/fixtures.json')
TSV = Path('verification/round93/fixtures.tsv')
MIN, MAX = -(1 << 63), (1 << 63)-1
CAP, WORD = 1 << 64, (1 << 64)-1


def checked(x):
    return x if MIN <= x <= MAX else None


def mh(u, old, new):
    if any(a > b for a,b in (u,old,new)):
        return 'InvalidInterval'
    lo, hi = old[0]-new[1], old[1]-new[0]
    if checked(lo) is None or checked(hi) is None:
        return 'Overflow'
    if u[1] <= min(0,lo):
        return 'Accept'
    if min(0,hi) < u[0]:
        return 'Reject'
    return 'Ambiguous'


def select(ws,r):
    # Prefix oracle, not the native subtraction loop.
    return next((i for i in range(len(ws)) if sum(ws[:i]) <= r < sum(ws[:i+1])),None)


def rank(b,w):
    if not 0 < b <= CAP:
        return 'InvalidBound'
    q,r=divmod(w,b)
    return r if q < CAP//b else 'Retry'


def resample(ws,w):
    t=sum(ws)
    if not t:
        return 'ZeroTotal'
    if t>CAP:
        return 'WeightOverflow'
    r=rank(t,w)
    return select(ws,r) if isinstance(r,int) else r


def opt(v):
    return 'none' if v is None else f'some ({v})'


def enum(v):
    return '.'+v[0].lower()+v[1:]


def render():
    code=['import AxiomInferNativeReference.Foundation','','-- Generated independent exact-integer conformance fixtures.',
          'namespace AxiomInfer.NativeReference.Round93','open AxiomInfer.NativeReference AxiomInfer.Execution','']
    cases=[]
    tsv=[]
    def guard(kind,args,value,expr):
        cid=f'native93-{len(cases)+1:04}'
        cases.append({'id':cid,'kind':kind,'args':args,'expected':value,'guard':expr})
        code.extend([f'-- {cid}: {kind}','#guard '+expr])
        def field(x):
            if isinstance(x,list):
                return ','.join(map(str,x))
            return 'None' if x is None else str(x)
        tsv.append('\t'.join([cid,kind,*map(field,args),field(value)]))
    endpoints=[MIN,MIN+1,-2,-1,0,1,2,MAX-1,MAX]
    for name,fn in [('add64',lambda a,b:a+b),('sub64',lambda a,b:a-b),('mul64',lambda a,b:a*b)]:
        for a,b in product(endpoints,repeat=2):
            v=checked(fn(a,b));guard(name,[a,b],v,f'{name} ({a}) ({b}) == {opt(v)}')
    intervals=[(MIN,MIN),(MIN,MAX),(-5,-4),(-2,-2),(-2,1),(0,0),(1,3),(MAX,MAX),(2,1)]
    for j,u in enumerate(intervals):
        for k,old in enumerate(intervals):
            # Include every old/u pair plus rotated new, and explicit boundary ties.
            new=intervals[(2*j+k)%len(intervals)]
            v=mh(u,old,new);guard('mh64',[list(u),list(old),list(new)],v,f'mhRaw ({u[0]},{u[1]}) ({old[0]},{old[1]}) ({new[0]},{new[1]}) == {enum(v)}')
    for u,old,new in [((-3,-3),(0,0),(3,3)),((-2,-2),(0,0),(3,3)),((-4,-2),(0,0),(3,3))]:
        v=mh(u,old,new);guard('mh64',[list(u),list(old),list(new)],v,f'mhRaw ({u[0]},{u[1]}) ({old[0]},{old[1]}) ({new[0]},{new[1]}) == {enum(v)}')
    weights=[[],[0],[1],[0,2,0,3],[2,1,0],[WORD,1],[WORD,2],[0,WORD,WORD],[0,0]]
    for ws in weights:
        for w in [0,1,2,3,4,5,WORD-2,WORD-1,WORD]:
            v=select(ws,w);guard('select_rank',[ws,w],v,f'selectWord {ws} {w} == {opt(v)}')
            v=resample(ws,w);e=f'.ancestor {v}' if isinstance(v,int) else enum(v)
            guard('resample_one',[ws,w],v,f'resampleOne {ws} {w} == {e}')
    for b in [0,1,2,3,5,7,1<<32,(1<<63)+1,WORD,CAP,CAP+1,(1<<128)-1]:
        for w in sorted({0,1,2,WORD-1,WORD,*(x for x in [CAP//max(b,1)*b-1,CAP//max(b,1)*b] if 0<=x<=WORD)}):
            v=rank(b,w);e=f'.rank {v}' if isinstance(v,int) else enum(v)
            guard('bounded_rank',[b,w],v,f'rankWord {b} {w} == {e}')
    for r,h,l in [(0,0,0),(1,0,0),(1,WORD,0),(1,1,1),(2,WORD//2,1),(2,WORD//2+1,0),(3,WORD//3,0),(3,WORD//3,1),(1<<32,(1<<32)-1,(1<<32)-1),(WORD,1,0),(WORD,1,1),(WORD,2,0),(WORD,0,WORD)]:
        v=h*r+l if l<r and h*r+l<CAP else None
        guard('pack_pair',[r,h,l],v,f'packPair {r} {h} {l} == {opt(v)}')
    for a in [[0,0,0,0,0],[WORD,(1<<32)-1,WORD,(1<<32)-1,WORD],[1,2,3,4,5],[1,2,3,5,5],[1,3,3,4,5],[WORD,0,1,(1<<32)-1,0]]:
        c=[a[0],a[1]*(1<<32)+a[3],a[2],a[4]]
        def tup(x): return '⟨'+','.join(map(str,x))+'⟩'
        guard('encode_address',[a],c,f'encode {tup(a)} == {tup(c)}')
        guard('decode_address',[c],a,f'decode {tup(c)} == {tup(a)}')
    code.extend(['','end AxiomInfer.NativeReference.Round93',''])
    return '\n'.join(code),json.dumps({'policy':'Independent big-integer expected outputs; finite vectors are not Rust all-input proof.','cases':cases},indent=2,sort_keys=True)+'\n','\n'.join(tsv)+'\n'


def build():
    code,data,_=render()
    return code,data


def main():
    for p,s in zip((TEST,DATA,TSV),render(),strict=True):
        (ROOT/p).write_text(s,encoding='utf-8')

if __name__=='__main__':
    main()

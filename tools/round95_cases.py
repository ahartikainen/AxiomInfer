"""Independent integer and rational oracles for the shared L4 contracts.

These guards exercise the executable models, not the hypothetical premises of
real-valued theorems. Neither the finite cases nor their passing receipts can
promote a certification gate or certify the Rust extraction boundary.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
from itertools import product

ROOT = Path(__file__).resolve().parents[1]
TEST = Path('tests/round95/SharedContracts.lean')
DATA = Path('verification/round95/fixtures.json')
SOURCES = tuple(Path('AxiomInferRound95') / (name + '.lean')
                for name in ('WordLoops', 'TrajectoryBounds', 'KernelBounds', 'RankTree'))
PREFIX = 'AxiomInfer.L4Campaign.Round95.'
CAP, WORD = 2**64, 2**64-1
MIN, MAX = -2**63, 2**63-1


def opt(v):
    return 'none' if v is None else f'some ({v})'


def prefix_rank(ws, rank):
    return next((i for i in range(len(ws))
                 if sum(ws[:i]) <= rank < sum(ws[:i+1])), None)


def rank_word(b, w):
    if not 0 < b <= CAP:
        return '.invalidBound'
    q, r = divmod(w, b)
    return '.retry' if q >= CAP//b else f'.rank {r}'


def resample(ws, w):
    s = sum(ws)
    if not s:
        return '.zeroTotal'
    if s > CAP:
        return '.weightOverflow'
    if w//s >= CAP//s:
        return '.retry'
    i = prefix_rank(ws, w%s)
    assert i is not None
    return f'.ancestor {i}'


def mh(u, a, b):
    if any(x > y for x, y in (u, a, b)):
        return '.invalidInterval'
    lo, hi = a[0]-b[1], a[1]-b[0]
    if not (MIN <= lo <= MAX and MIN <= hi <= MAX):
        return '.overflow'
    if u[1] <= min(lo, 0):
        return '.accept'
    return '.reject' if min(hi, 0) < u[0] else '.ambiguous'


def rat(x):
    x = Q(x)
    return f'(({x.numerator} : ℚ) / {x.denominator})'


def tree(ws, bad_mass=False, bad_count=False):
    assert ws
    if len(ws) == 1:
        assert not bad_mass and not bad_count
        return f'(RankTree.leaf {ws[0]})'
    k = len(ws)//2
    return (f'(RankTree.node {tree(ws[:k])} {tree(ws[k:])} '
            f'{sum(ws)+int(bad_mass)} {len(ws)+int(bad_count)})')


def build():
    code = ['import ' + '.'.join(p.with_suffix('').parts) for p in SOURCES]
    code += ['', 'namespace AxiomInfer.L4Campaign.Round95',
             'open AxiomInfer.NativeReference AxiomInfer.Execution', '']
    cases = []

    def guard(kind, args, expected, expr):
        cid = f'contracts95-{len(cases)+1:04d}'
        cases.append(dict(id=cid, kind=kind, args=args, expected=expected, guard=expr))
        code.extend([f'-- {cid}: {kind}', '#guard ' + expr])

    for n in [0, 1, 2**32-1, WORD-1, WORD, CAP, CAP+1, 2**128]:
        out = n if n < CAP else None
        guard('narrow_unsigned', [n], out, f'narrowUnsigned {n} == {opt(out)}')
    for r, h, l in product([0, 1, 2, 3, 2**32, WORD], [0, 1, 2**32, WORD], [0, 1, WORD]):
        v = h*r+l if l < r and h*r+l < CAP else None
        guard('pack_loop', [r,h,l], v, f'packLoop {r} {h} {l} == {opt(v)}')
    weights = [[], [0], [1], [0, 2, 0, 3], [3,0,1], [WORD,1], [WORD,2], [0,WORD,WORD]]
    for ws in weights:
        for w in [0,1,2,3,4,5,WORD-1,WORD]:
            v = prefix_rank(ws,w)
            offset = 19
            o = None if v is None else offset+v
            guard('scan_from', [ws,offset,w], o, f'scanFrom {offset} {w} {ws} == {opt(o)}')
            out = resample(ws,w)
            guard('resample_loop', [ws,w], out, f'resampleLoop {ws} {w} == {out}')
    for b in [0,1,2,3,5,7,2**32,2**63+1,WORD,CAP,CAP+1,2**128-1]:
        cutoff = CAP//max(b,1)*b
        for w in sorted({0,1,WORD-1,WORD,*[x for x in (cutoff-1,cutoff) if 0<=x<=WORD]}):
            out = rank_word(b,w)
            guard('rank_wide',[b,w],out,f'rankWide {b} {w} == {out}')
    intervals = [(MIN,MIN),(MIN,MAX),(-5,-4),(-2,-2),(-2,1),(0,0),(1,3),(MAX,MAX),(2,1)]
    for j,u in enumerate(intervals):
        for k,a in enumerate(intervals):
            b = intervals[(2*j+k)%len(intervals)]
            out = mh(u,a,b)
            guard('mh_branch',[u,a,b],out,f'mhBranch ({u[0]},{u[1]}) ({a[0]},{a[1]}) ({b[0]},{b[1]}) == {out}')
    for ws in [[],[0],[1],[1,2],[0,2,0,3],[WORD,2],[WORD,1]]:
        for words in [[],[WORD],[WORD,WORD,0],[WORD,2,0],[0,WORD],[WORD-1,WORD]]:
            out = next(((k,resample(ws,w)) for k,w in enumerate(words) if resample(ws,w) != '.retry'),None)
            e = 'none' if out is None else f'some ({out[0]}, {out[1]})'
            guard('supplied_tape',[ws,words],out,f'firstResolved (resampleAttempt {ws}) {words} == {e}')
    for ws in [[0],[1],[0,0],[0,2,0,3],[2,1,0],[0,1,0,1,0],[WORD,1],[WORD,2]]:
        for w in sorted({0,1,2,3,4,5,sum(ws),max(0,sum(ws)-1)}):
            v = prefix_rank(ws,w)
            guard('rank_tree',[ws,w],v,f'RankTree.checked {tree(ws)} {w} == some ({opt(v)})')
        if len(ws)>1:
            for m,c in [(True,False),(False,True),(True,True)]:
                guard('rank_tree_corrupt',[ws,m,c],None,f'RankTree.checked {tree(ws,m,c)} 0 == none')
    # Corrupted nested count, although the root mass/count agree with its children.
    nested = '(RankTree.node (RankTree.node (RankTree.leaf 1) (RankTree.leaf 2) 3 3) (RankTree.leaf 4) 7 4)'
    guard('rank_tree_corrupt_nested',[],None,f'RankTree.checked {nested} 0 == none')
    for rho,err,initial,n in product([Q(0),Q(1,2),Q(1),Q(3,2)], [Q(0),Q(1,16)], [Q(0),Q(1,3)], [0,1,3,8]):
        out = rho**n*initial+err*sum((rho**j for j in range(n)),Q(0))
        guard('affine_budget',list(map(str,[rho,err,initial,n])),str(out),
              f'affineBudget {rat(rho)} {rat(err)} {rat(initial)} {n} == {rat(out)}')
    for rho,initial,base,n in product([Q(0),Q(1,3),Q(1),Q(2)], [Q(0),Q(2,7)], [Q(0),Q(1,16)], [0,1,4,6]):
        out = rho**n*initial+sum((rho**(n-1-i)*base*(i+1) for i in range(n)),Q(0))
        guard('varying_budget',list(map(str,[rho,initial,base,n])),str(out),
              f'varyingBudget {rat(rho)} {rat(initial)} (fun k => {rat(base)} * ((k : ℚ)+1)) {n} == {rat(out)}')
    # Use an independently composed affine matrix for the kick/drift/kick law.
    for lg,lv,eg,ev,n in product([Q(0),Q(1,2)],[Q(0),Q(2,3)],[Q(0),Q(1,16)],[Q(0),Q(1,32)],[0,1,4]):
        q,p = Q(1,5),Q(2,7)
        q0,p0=q,p
        for _ in range(n):
            q,p = ((1+lv*lg)*q+lv*p+ev+lv*eg,
                   (2*lg+lg*lg*lv)*q+(1+lg*lv)*p+2*eg+lg*ev+lg*lv*eg)
        guard('phase_budget',list(map(str,[lg,lv,eg,ev,q0,p0,n])),[str(q),str(p)],
              f'phaseBudgets {rat(lg)} {rat(lv)} {rat(eg)} {rat(ev)} ({rat(q0)},{rat(p0)}) {n} == ({rat(q)},{rat(p)})')
    code += ['', 'end AxiomInfer.L4Campaign.Round95', '']
    return '\n'.join(code), json.dumps({'policy':'Independent exact arithmetic; all guards preserve the reference scope, not L4 certification.', 'cases':cases},indent=2,sort_keys=True)+'\n'


if __name__ == '__main__':
    for path, text in zip((TEST,DATA),build(),strict=True):
        (ROOT/path).write_text(text,encoding='utf-8')

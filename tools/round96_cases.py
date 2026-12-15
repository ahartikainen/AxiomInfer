"""Frozen Rust vectors replayed against the new trap-aware typed MIR models.

The 577 inherited vectors keep the independently generated expectations of
Round 93. Additional cases test explicit machine assertion boundaries outside
or at the edge of the admitted slice/arithmetic contracts.
"""
from pathlib import Path
from itertools import product
import json
from . import native_foundation_cases as base

ROOT = base.ROOT
TEST = Path('tests/round96/WordMir.lean')
DATA = Path('verification/round96/fixtures.json')
SOURCES = (Path('AxiomInferRound96/WordMir.lean'),)
PREFIX = 'AxiomInfer.L4Campaign.Round96.'


def build():
    _, old, _ = base.render()
    code = ['import AxiomInferRound96.WordMir', '',
            'namespace AxiomInfer.L4Campaign.Round96',
            'open AxiomInfer.NativeReference AxiomInfer.Execution', '']
    cases = []

    def guard(kind, args, expected, expr, original=None):
        cid = f'mir96-{len(cases)+1:04d}'
        cases.append(dict(id=cid, kind=kind, args=args, expected=expected,
                          guard=expr, original_case=original))
        code.extend([f'-- {cid}: {kind}', '#guard ' + expr])

    def tup(a):
        return '⟨'+','.join(map(str, a))+'⟩'

    for row in json.loads(old)['cases']:
        k, a, v = row['kind'], row['args'], row['expected']
        if k in ('add64', 'sub64', 'mul64'):
            expr = f'mirChecked .{k[:-2]} ({a[0]}) ({a[1]}) == {base.opt(v)}'
        elif k == 'mh64':
            expr = f'mirMh ({a[0][0]},{a[0][1]}) ({a[1][0]},{a[1][1]}) ({a[2][0]},{a[2][1]}) == {base.enum(v)}'
        elif k == 'select_rank':
            expr = f'mirScanFrom 0 {a[1]} {a[0]} == some ({base.opt(v)})'
        elif k == 'resample_one':
            e = f'.ancestor {v}' if isinstance(v, int) else base.enum(v)
            expr = f'mirResample {a[0]} {a[1]} == some ({e})'
        elif k == 'bounded_rank':
            e = f'.rank {v}' if isinstance(v, int) else base.enum(v)
            expr = f'mirRank (BitVec.ofNat 128 {a[0]}) {a[1]} == some ({e})'
        elif k == 'pack_pair':
            expr = f'mirPack {a[0]} {a[1]} {a[2]} == {base.opt(v)}'
        elif k == 'encode_address':
            expr = f'mirEncode {tup(a[0])} == some {tup(v)}'
        elif k == 'decode_address':
            expr = f'mirDecode {tup(a[0])} == {tup(v)}'
        else:
            raise ValueError(k)
        guard(k, a, v, expr, row['id'])
    # Independent integer oracle for 128-bit overflow assertions.
    cap128 = 2**128
    xs = [0, 1, 2, base.WORD, base.CAP, cap128-2, cap128-1]
    for op, f in [('checkedAddBV', lambda a, b: a+b), ('checkedMulBV', lambda a, b: a*b)]:
        for a,b in product(xs, repeat=2):
            n = f(a,b)
            v = n if n < cap128 else None
            expected = 'none' if v is None else f'some (BitVec.ofNat 128 {v})'
            guard(op, [a,b], v, f'{op} (BitVec.ofNat 128 {a}) (BitVec.ofNat 128 {b}) == {expected}')
    # Index increment is part of the iterator contract. These synthetic
    # offsets exercise the trap branch; they are not valid Rust slices of
    # that size and are not represented as native test vectors.
    for offset, ws, rank in [(base.WORD, [], 0), (base.WORD, [1], 0),
                            (base.WORD-1, [1], 0), (base.WORD-1, [0,1], 0),
                            (base.WORD-2, [0,1], 0), (0, [0,0], base.WORD)]:
        off, r = offset, rank
        value = None
        trapped = False
        for w in ws:
            if off == base.WORD:
                trapped = True
                break
            if r < w:
                value = off
                break
            r -= w
            off += 1
        expected = 'none' if trapped else f'some ({base.opt(value)})'
        guard('scan_boundary', [offset,ws,rank], {'trap':trapped,'index':value},
              f'mirScanFrom {offset} {rank} {ws} == {expected}')
    for acc, ws in [(0, []), (base.CAP, [0]), (base.CAP,[1]), (base.WORD,[1]),
                    (base.WORD,[2]), (cap128-1,[1]), (cap128-2,[1])]:
        total, trap, excess = acc, False, False
        for w in ws:
            total += w
            if total >= cap128:
                trap = True
                break
            if total > base.CAP:
                excess = True
                break
        value = None if excess or trap else total
        expected = 'none' if trap else f'some ({base.opt(value)})'
        guard('accumulate_boundary', [acc,ws], {'trap':trap,'total':value},
              f'mirAccumulate (BitVec.ofNat 128 {acc}) {ws} == {expected}')
    code.extend(['', 'end AxiomInfer.L4Campaign.Round96', ''])
    return '\n'.join(code), json.dumps({'policy':'577 frozen native oracle vectors plus explicit typed assertion boundary cases; no Rust compiler proof.', 'cases':cases},indent=2,sort_keys=True)+'\n'


def main():
    for p,s in zip((TEST,DATA),build(),strict=True):
        (ROOT/p).write_text(s,encoding='utf-8')

if __name__ == '__main__':
    main()

"""Bind the narrow Lean MIR decoder to the exact reviewed release function bodies.

The hosted Round 96 native regression compares the whole emitted file byte for
byte with the same reviewed file. This suite regenerates both raw text and
normalized lines from those bytes, kernel-checks the latter and exercises the
raw-text decoder. No Rust/compiler/stdlib certification is implied.
"""
from pathlib import Path
import hashlib
import json
import re
from . import native_foundation_cases as base

ROOT = base.ROOT
TEST = Path('tests/round98/CheckedMir.lean')
DATA = Path('verification/round98/fixtures.json')
BODIES = Path('AxiomInferRound98/Bodies.lean')
SOURCES = (Path('AxiomInferRound98/CheckedMir.lean'), BODIES)
PREFIX = 'AxiomInfer.L4Campaign.Round98.'
TEMPLATE = Path('verification/round96/reviewed-native.mir')
OPS = ('add', 'sub', 'mul')


def literal(value):
    return json.dumps(value, ensure_ascii=False)


def body_texts():
    # Require exactly one complete body of each named public function.
    raw = (ROOT / TEMPLATE).read_bytes()
    text = raw.decode('utf-8')
    bodies = {}
    for op in OPS:
        found = re.findall(r'(?ms)^fn ' + op + r'64\(.*?^}', text)
        if len(found) != 1:
            raise ValueError('missing or duplicate signed MIR body: ' + op)
        bodies[op] = found[0]
    return raw, bodies


def normalized(text):
    return [line.strip(' \t\r') for line in text.split('\n') if line.strip(' \t\r')]


def body_source(bodies):
    lines = ['import AxiomInferRound98.CheckedMir', '',
             'set_option autoImplicit false', 'set_option maxRecDepth 8192',
             'set_option maxHeartbeats 4000000',
             'namespace AxiomInfer.L4Campaign.Round98', '']
    for op, text in bodies.items():
        rows = ', '.join(map(literal, normalized(text)))
        lines.extend([f'def {op}Text : String := {literal(text)}', '',
                      f'def {op}Lines : List String := [{rows}]', '',
                      f'theorem {op}_decoded : checkedLines .{op} {op}Lines = some (graph .{op}) := by decide', '',
                      f'theorem {op}_lines_refine (a b : Int64) : runLines .{op} {op}Lines a b = some (reference .{op} a b) :=',
                      f'  accepted_lines_execution .{op} {op}Lines (graph .{op}) a b {op}_decoded', '',
                      f'theorem {op}_text_refines (a b : Int64) (h : tokenize {op}Text = {op}Lines) :',
                      f'    runText .{op} {op}Text a b = some (reference .{op} a b) := by',
                      f'  apply accepted_text_execution .{op} {op}Text (graph .{op}) a b',
                      f'  simpa [checked, h] using {op}_decoded', ''])
    lines.append('end AxiomInfer.L4Campaign.Round98')
    return '\n'.join(lines) + '\n'


def build(check_source=True):
    raw, bodies = body_texts()
    if check_source and (ROOT / BODIES).read_text(encoding='utf-8') != body_source(bodies):
        raise ValueError('generated signed MIR body source drift')
    lines = ['import AxiomInferRound98.Bodies', '', 'namespace AxiomInfer.L4Campaign.Round98', '']
    cases = []

    def guard(kind, args, expected, expr, original=None):
        cid = f'mir98-{len(cases)+1:04d}'
        cases.append(dict(id=cid, kind=kind, args=args, expected=expected,
                          guard=expr, original_case=original))
        lines.extend([f'-- {cid}: {kind}', '#guard ' + expr])

    for op, body in bodies.items():
        guard('raw_normalization', [op], True, f'tokenize {op}Text == {op}Lines')
        guard('raw_graph_decode', [op], True, f'checked .{op} {op}Text == some (graph .{op})')
        # Every mutation is a distinct syntactic/semantic corruption. The
        # interpreter must reject rather than execute an unreviewed graph.
        variants = {
            'argument_type': body.replace('_1: i64', '_1: u64', 1),
            'overflow_opcode': body.replace(op.capitalize()+'WithOverflow',
                                            ('Sub' if op == 'add' else 'Add')+'WithOverflow', 1),
            'operand_order': body.replace('copy _1, copy _2', 'copy _2, copy _1', 1),
            'wrong_projection': body.replace('_5.0: i64', '_5.1: i64', 1),
            'missing_storage_live': body.replace('StorageLive(_3);', '', 1),
            'early_storage_dead': body.replace('StorageLive(_4);', 'StorageDead(_4);', 1),
            'swapped_branch': body.replace('[0: bb4, otherwise: bb2]', '[0: bb2, otherwise: bb4]', 1),
            'wrong_cold_target': body.replace('return: bb3', 'return: bb4', 1),
            'wrong_return': body.replace('Option::<i64>::Some(copy _3)', 'const Option::<i64>::None', 1),
            'wrong_jump': body.replace('goto -> bb1;', 'goto -> bb0;', 1),
            'duplicate_block': body.replace('bb3: {', 'bb2: {', 1),
            'unknown_instruction': body.replace('StorageLive(_5);', 'nop;', 1),
            'trailing_text': body + '\nunreachable;',
            'truncation': body[:-1],
        }
        for kind, changed in variants.items():
            if changed == body:
                raise ValueError(f'ineffective MIR mutation: {op}/{kind}')
            guard('reject_'+kind, [op], True, f'(checked .{op} {literal(changed)}).isNone')
        # Layout-only variation is allowed, but byte-level native matching is
        # still required by the independent Round 96 native audit.
        guard('layout', [op], True, f'checked .{op} {literal(chr(10)+body.replace(chr(10), chr(13)+chr(10))+chr(10))} == some (graph .{op})')

    _, old, _ = base.render()
    for row in json.loads(old)['cases']:
        k, a, v = row['kind'], row['args'], row['expected']
        if k not in tuple(op+'64' for op in OPS):
            continue
        op = k[:-2]
        guard(k, a, v, f'runText .{op} {op}Text ({a[0]}) ({a[1]}) == some ({base.opt(v)})', row['id'])

    # Malformed execution must not confuse invalid interpreter execution with
    # the ordinary Rust None result. The checker already excludes these graphs.
    guard('dead_local_read', [], True, '(step 1 2 {} .projectWord).isNone')
    guard('double_live', [], True, '(steps 1 2 [.live .word, .live .word] {}).isNone')
    guard('dead_local_write', [], True, '(step 1 2 {} (.overflow .add)).isNone')
    guard('uninitialized_word', [], True, '(steps 1 2 [.live .word, .someResult] {}).isNone')
    guard('return_uninitialized', [], True, '(run 1 2 [(0, ⟨[], .ret⟩)]).isNone')
    guard('fuel_exhausted', [], True, '(run 1 2 [(0, ⟨[], .jump 0⟩)]).isNone')
    lines.extend(['', 'end AxiomInfer.L4Campaign.Round98', ''])
    data = dict(schema_version=1, reviewed_mir_sha256=hashlib.sha256(raw).hexdigest(),
                bodies={op: hashlib.sha256(text.encode()).hexdigest() for op, text in bodies.items()}, cases=cases)
    return '\n'.join(lines), json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False)+'\n'


def main():
    raw, bodies = body_texts()
    (ROOT/BODIES).write_text(body_source(bodies), encoding='utf-8')
    code, data = build()
    (ROOT/TEST).write_text(code, encoding='utf-8')
    (ROOT/DATA).write_text(data, encoding='utf-8')


if __name__ == '__main__':
    main()

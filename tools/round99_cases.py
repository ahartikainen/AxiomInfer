"""Frozen, reviewed word-instruction mapping and independent executable fixtures.

This is deliberately not a general MIR translator. The reviewed full module
hash, exact declaration header, each recognized line and its position are
checked separately from the Lean interpreter's all-input proofs.
"""
from pathlib import Path
import hashlib
import json
import re
from . import native_foundation_cases as base

ROOT = base.ROOT
TEST = Path('tests/round99/WordProgram.lean')
DATA = Path('verification/round99/fixtures.json')
SYNTAX = Path('AxiomInferRound99/Syntax.lean')
BODIES = Path('AxiomInferRound99/Bodies.lean')
SOURCES = (Path('AxiomInferRound99/WordProgram.lean'), SYNTAX,
           Path('AxiomInferRound99/Contracts.lean'), BODIES)
PREFIX = 'AxiomInfer.L4Campaign.Round99.'
TEMPLATE = Path('verification/round96/reviewed-native.mir')
MIR_SHA = '822ed9a6a1779a480812a503445573292c0fa829fe5d55798c8955e80584524c'
FUNCTIONS = {'rank': 'bounded_rank', 'encode': 'encode_address', 'decode': 'decode_address'}
# Explicit instruction mapping, reviewed against the pinned optimized MIR.
# Neither an arithmetic opcode nor a branch target is inferred from arbitrary text.
I = lambda expr: '.instruction (' + expr + ')'
T = lambda expr: '.terminator (' + expr + ')'
MAP = {
    'rank': {
        'switchInt(copy _1) -> [0: bb2, otherwise: bb1];': T('.zero 1 2 1'),
        '_3 = Gt(copy _1, const 18446744073709551616_u128);': I('.compare 3 .gt (.reg 1) (.lit (2^64))'),
        'switchInt(move _3) -> [0: bb3, otherwise: bb2];': T('.branch 3 3 2'),
        '_0 = const RankResult::InvalidBound;': I('.resultConst .invalidBound'),
        'goto -> bb8;': T('.jump 8'),
        '_4 = copy _2 as u128 (IntToInt);': I('.cast 4 (.reg 2) 128'),
        '_6 = Div(const 18446744073709551616_u128, copy _1);': I('.arithmetic 6 .div 128 (.lit (2^64)) (.reg 1)'),
        '_7 = MulWithOverflow(copy _6, copy _1);': I('.overflow 7 .mul 128 (.reg 6) (.reg 1)'),
        'assert(!move (_7.1: bool), "attempt to compute `{} * {}`, which would overflow", move _6, copy _1) -> [success: bb4, unwind continue];': T('.assertNoOverflow 7 4'),
        '_5 = move (_7.0: u128);': I('.pairWord 5 7'),
        '_8 = Ge(copy _4, copy _5);': I('.compare 8 .ge (.reg 4) (.reg 5)'),
        'switchInt(move _8) -> [0: bb6, otherwise: bb5];': T('.branch 8 6 5'),
        '_0 = const RankResult::Retry;': I('.resultConst .retry'),
        'goto -> bb7;': T('.jump 7'),
        '_10 = Rem(copy _4, copy _1);': I('.arithmetic 10 .rem 128 (.reg 4) (.reg 1)'),
        '_9 = move _10 as u64 (IntToInt);': I('.cast 9 (.reg 10) 64'),
        '_0 = RankResult::Rank(move _9);': I('.resultRank 9'),
    },
    'encode': {
        '_2 = copy (_1.0: u64);': I('.field 2 1 0'),
        '_6 = copy (_1.1: u32);': I('.field 6 1 1'),
        '_5 = copy _6 as u64 (IntToInt);': I('.cast 5 (.reg 6) 64'),
        '_7 = MulWithOverflow(copy _5, const 4294967296_u64);': I('.overflow 7 .mul 64 (.reg 5) (.lit (2^32))'),
        'assert(!move (_7.1: bool), "attempt to compute `{} * {}`, which would overflow", move _5, const 4294967296_u64) -> [success: bb1, unwind continue];': T('.assertNoOverflow 7 1'),
        '_4 = move (_7.0: u64);': I('.pairWord 4 7'),
        '_9 = copy (_1.3: u32);': I('.field 9 1 3'),
        '_8 = copy _9 as u64 (IntToInt);': I('.cast 8 (.reg 9) 64'),
        '_10 = AddWithOverflow(copy _4, copy _8);': I('.overflow 10 .add 64 (.reg 4) (.reg 8)'),
        'assert(!move (_10.1: bool), "attempt to compute `{} + {}`, which would overflow", move _4, move _8) -> [success: bb2, unwind continue];': T('.assertNoOverflow 10 2'),
        '_3 = move (_10.0: u64);': I('.pairWord 3 10'),
        '_11 = copy (_1.2: u64);': I('.field 11 1 2'),
        '_12 = copy (_1.4: u64);': I('.field 12 1 4'),
        '_0 = [move _2, move _3, move _11, move _12];': I('.resultFields false [2,3,11,12]'),
    },
    'decode': {
        '_2 = copy _1[0 of 1];': I('.field 2 1 0'),
        '_5 = copy _1[1 of 2];': I('.field 5 1 1'),
        '_4 = Div(copy _5, const 4294967296_u64);': I('.arithmetic 4 .div 64 (.reg 5) (.lit (2^32))'),
        '_3 = move _4 as u32 (IntToInt);': I('.cast 3 (.reg 4) 32'),
        '_6 = copy _1[2 of 3];': I('.field 6 1 2'),
        '_8 = Rem(copy _5, const 4294967296_u64);': I('.arithmetic 8 .rem 64 (.reg 5) (.lit (2^32))'),
        '_7 = move _8 as u32 (IntToInt);': I('.cast 7 (.reg 8) 32'),
        '_9 = copy _1[3 of 4];': I('.field 9 1 3'),
        '_0 = DrawAddress { run: move _2, chain: move _3, transition: move _6, purpose: move _7, draw: move _9 };': I('.resultFields true [2,3,6,7,9]'),
    },
}


def lit(x):
    return json.dumps(x, ensure_ascii=False)


def normalized(text):
    return [line.strip(' \t\r') for line in text.split('\n') if line.strip(' \t\r')]


def body_texts():
    raw = (ROOT/TEMPLATE).read_bytes()
    if hashlib.sha256(raw).hexdigest() != MIR_SHA:
        raise ValueError('reviewed word MIR digest changed; independent instruction mapping review required')
    out = {}
    for key, name in FUNCTIONS.items():
        matches = re.findall(r'(?ms)^fn '+name+r'\(.*?^}', raw.decode())
        if len(matches) != 1:
            raise ValueError('missing or duplicate function: '+name)
        out[key] = matches[0]
    return out


def body_parts(key, text):
    lines = normalized(text)
    start = lines.index('bb0: {')
    header, rest = lines[:start], lines[start:]
    tokens, blocks = {}, []
    i = 0
    while i < len(rest)-1:
        m = re.fullmatch(r'bb(\d+): \{', rest[i])
        if m is None:
            raise ValueError('unexpected block start')
        n = int(m[1]); tokens[rest[i]] = f'.start {n}'; i += 1
        code, term = [], None
        while rest[i] != '}':
            line = rest[i]
            m = re.fullmatch(r'Storage(Live|Dead)\(_(\d+)\);', line)
            if m:
                expr = I(f'.storage{m[1]} {m[2]}')
            elif line == 'return;':
                expr = T('.ret')
            else:
                expr = MAP[key][line]
            if term is not None:
                raise ValueError('instruction after terminator')
            tokens[line] = expr
            if expr.startswith('.instruction ('):
                code.append(expr[len('.instruction ('):-1])
            else:
                term = expr[len('.terminator ('):-1]
            i += 1
        if term is None:
            raise ValueError('missing terminator')
        blocks.append(f'({n}, ⟨[{", ".join(code)}], {term}⟩)')
        i += 1
    if rest[i:] != ['}'] or set(MAP[key]) - set(tokens):
        raise ValueError('unaccounted instruction or trailing tokens')
    tokens['}'] = '.close'
    return header, tokens, blocks


def syntax_source(bodies):
    out = ['import AxiomInferRound99.WordProgram', '', 'set_option autoImplicit false',
           'set_option maxRecDepth 8192', 'namespace AxiomInfer.L4Campaign.Round99', '',
           'inductive Kind where', '  | rank | encode | decode', '  deriving DecidableEq, BEq, Repr', '']
    parts = {k: body_parts(k, t) for k,t in bodies.items()}
    for k,(header,tokens,blocks) in parts.items():
        out += [f'def {k}Header : List String := [{", ".join(map(lit,header))}]', '',
                f'def {k}Token : String → Option Token']
        out += [f'  | {lit(line)} => some ({expr})' for line,expr in tokens.items()]
        out += ['  | _ => none', '', f'def {k}Graph : Program :=', '  ['+',\n   '.join(blocks)+']', '']
    out += ['def header : Kind → List String', *[f'  | .{k} => {k}Header' for k in parts], '',
            'def token : Kind → String → Option Token', *[f'  | .{k} => {k}Token' for k in parts], '',
            'def graph : Kind → Program', *[f'  | .{k} => {k}Graph' for k in parts], '',
            'def blockCount : Kind → Nat', *[f'  | .{k} => {len(v[2])}' for k,v in parts.items()], '',
            'def decodeProgramLines (k : Kind) (lines : List String) : Option Program := do',
            '  if lines.take (header k).length != header k then none else',
            '    let ts ← (lines.drop (header k).length).mapM (token k)',
            '    blocks (blockCount k) ts', '',
            'def checkedLines (k : Kind) (lines : List String) : Option Program := do',
            '  let p ← decodeProgramLines k lines', '  if p = graph k then some p else none', '',
            'def checked (k : Kind) (text : String) : Option Program := checkedLines k (tokenize text)', '',
            'def runLines (k : Kind) (lines : List String) (s : State) : Option Result :=',
            '  (checkedLines k lines).bind (fun p => run p s)', '',
            'def runText (k : Kind) (text : String) (s : State) : Option Result :=',
            '  (checked k text).bind (fun p => run p s)', '',
            'theorem accepted_graph (k : Kind) (lines : List String) (p : Program)',
            '    (h : checkedLines k lines = some p) : p = graph k := by',
            '  unfold checkedLines at h', '  cases hd : decodeProgramLines k lines with',
            '  | none => simp [hd] at h', '  | some q =>', '    by_cases he : q = graph k',
            '    · simpa [hd,he] using h.symm', '    · simp [hd,he] at h', '',
            'theorem accepted_lines_execution (k : Kind) (lines : List String) (p : Program) (s : State)',
            '    (h : checkedLines k lines = some p) : runLines k lines s = run (graph k) s := by',
            '  simp [runLines,h,accepted_graph k lines p h]', '',
            'theorem accepted_text_execution (k : Kind) (text : String) (p : Program) (s : State)',
            '    (h : checked k text = some p) : runText k text s = run (graph k) s :=',
            '  accepted_lines_execution k (tokenize text) p s h', '',
            'theorem rejected_text (k : Kind) (text : String) (s : State)',
            '    (h : checked k text = none) : runText k text s = none := by simp [runText,h]', '',
            'end AxiomInfer.L4Campaign.Round99', '']
    return '\n'.join(out)


def body_source(bodies):
    out = ['import AxiomInferRound99.Contracts', '', 'set_option autoImplicit false',
           'set_option maxRecDepth 16384', 'set_option maxHeartbeats 8000000',
           'namespace AxiomInfer.L4Campaign.Round99', '']
    for k,t in bodies.items():
        out += [f'def {k}Text : String := {lit(t)}', '',
                f'def {k}Lines : List String := [{", ".join(map(lit,normalized(t)))}]', '',
                f'theorem {k}_decoded : checkedLines .{k} {k}Lines = some (graph .{k}) := by decide', '',
                f'theorem {k}_lines_execute (s : State) : runLines .{k} {k}Lines s = run (graph .{k}) s :=',
                f'  accepted_lines_execution .{k} {k}Lines (graph .{k}) s {k}_decoded', '',
                f'theorem {k}_text_executes (s : State) (h : tokenize {k}Text = {k}Lines) :',
                f'    runText .{k} {k}Text s = run (graph .{k}) s := by',
                f'  apply accepted_text_execution .{k} {k}Text (graph .{k}) s',
                f'  simpa [checked,h] using {k}_decoded', '']
    # Connect the kernel-checked concrete normalized bodies to the all-input
    # reference contracts, not only to the generic graph executor.
    contracts = {
        'rank': ('(b w : Nat) (hw : w < 2^64)', '(rankInput b w)',
                 'some (rankReference b w)', 'rank_graph_exec b w hw'),
        'encode': ('(r c t p d : Nat) (hc : c < 2^32) (hp : p < 2^32)',
                   '(fieldInput [r,c,t,p,d])', 'some (.encoded [r,packed c p,t,d])',
                   'encode_graph_exec r c t p d hc hp'),
        'decode': ('(r x t d : Nat) (hx : x < 2^64)', '(fieldInput [r,x,t,d])',
                   'some (.address [r,x/2^32,t,x%2^32,d])', 'decode_graph_exec r x t d hx'),
    }
    for k,(args,state,expected,proof) in contracts.items():
        out += [f'theorem {k}_lines_refine {args} :',
                f'    runLines .{k} {k}Lines {state} = {expected} :=',
                f'  ({k}_lines_execute {state}).trans ({proof})', '',
                f'theorem {k}_text_refines {args} (h : tokenize {k}Text = {k}Lines) :',
                f'    runText .{k} {k}Text {state} = {expected} :=',
                f'  ({k}_text_executes {state} h).trans ({proof})', '']
    return '\n'.join(out+['end AxiomInfer.L4Campaign.Round99',''])


def build(check_source=True):
    bodies = body_texts()
    if check_source and ((ROOT/SYNTAX).read_text()!=syntax_source(bodies) or (ROOT/BODIES).read_text()!=body_source(bodies)):
        raise ValueError('generated word decoder source drift')
    lines = ['import AxiomInferRound99.Bodies', '', 'namespace AxiomInfer.L4Campaign.Round99', '']
    cases = []
    def guard(kind,args,value,expr,original=None):
        cid=f'mir99-{len(cases)+1:04d}'
        cases.append(dict(id=cid,kind=kind,args=args,expected=value,guard=expr,original_case=original))
        lines.extend([f'-- {cid}: {kind}', '#guard '+expr])
    for k,t in bodies.items():
        guard('raw_normalization',[k],True,f'tokenize {k}Text == {k}Lines')
        guard('raw_decode',[k],True,f'checked .{k} {k}Text == some (graph .{k})')
        guard('layout',[k],True,f'checked .{k} {lit(chr(10)+t.replace(chr(10),chr(13)+chr(10)))} == some (graph .{k})')
        # Every unique instruction is mutated, one at a time; each nonempty
        # declaration line and structural block label is also challenged.
        raw_lines = t.split('\n')
        for i,raw_line in enumerate(raw_lines):
            line=raw_line.strip(' \t\r')
            if not line or line == '}':
                continue
            changed_lines=raw_lines.copy()
            changed_lines[i]='        unknown_mir_line;'
            changed='\n'.join(changed_lines)
            guard('reject_mutation',[k,i,line],True,f'(checked .{k} {lit(changed)}).isNone')
        targeted = {
            'rank': [('zero_branch','[0: bb2, otherwise: bb1]','[0: bb1, otherwise: bb2]'),
                     ('cutoff_capacity','18446744073709551616_u128','18446744073709551615_u128'),
                     ('cutoff_op','MulWithOverflow','AddWithOverflow'),
                     ('assert_polarity','!move (_7.1: bool)','move (_7.1: bool)'),
                     ('remainder_op','Rem(copy _4, copy _1)','Div(copy _4, copy _1)'),
                     ('narrowing_width','move _10 as u64','move _10 as u32')],
            'encode': [('chain_field','(_1.1: u32)','(_1.3: u32)'),
                       ('radix','4294967296_u64','4294967295_u64'),
                       ('assert_target','success: bb1','success: bb2'),
                       ('purpose_field','(_1.3: u32)','(_1.1: u32)'),
                       ('checked_add','AddWithOverflow','MulWithOverflow'),
                       ('result_order','[move _2, move _3, move _11, move _12]','[move _2, move _3, move _12, move _11]')],
            'decode': [('input_index','_1[1 of 2]','_1[2 of 3]'),
                       ('divisor','4294967296_u64','4294967295_u64'),
                       ('quotient_op','Div(copy _5','Rem(copy _5'),
                       ('narrow_width','move _4 as u32','move _4 as u64'),
                       ('remainder_op','Rem(copy _5','Div(copy _5'),
                       ('field_order','chain: move _3','chain: move _7')],
        }
        for label,old,new in targeted[k]:
            changed=t.replace(old,new,1)
            if changed==t:
                raise ValueError(f'ineffective targeted mutation: {k}/{label}')
            guard('reject_'+label,[k],True,f'(checked .{k} {lit(changed)}).isNone')
        for label,changed in [('truncate',t[:-1]),('trailing',t+'\nunreachable;')]:
            guard('reject_'+label,[k],True,f'(checked .{k} {lit(changed)}).isNone')
    _,old,_=base.render()
    for row in json.loads(old)['cases']:
        k,a,v=row['kind'],row['args'],row['expected']
        if k=='bounded_rank':
            b,w=a; e=f'.rank {v}' if isinstance(v,int) else '.'+v[0].lower()+v[1:]
            expr=f'runText .rank rankText (rankInput {b} {w}) == some ({e})'
        elif k=='encode_address':
            expr=f'runText .encode encodeText (fieldInput {a[0]}) == some (.encoded {v})'
        elif k=='decode_address':
            expr=f'runText .decode decodeText (fieldInput {a[0]}) == some (.address {v})'
        else:
            continue
        guard(k,a,v,expr,row['id'])
    # Additional invalid interpreter states are not native outcomes.
    for label,expr in [('missing_register','(step empty (.cast 1 (.reg 2) 64)).isNone'),
                       ('wrong_tag','(step (put empty 1 (.flag true)) (.cast 2 (.reg 1) 64)).isNone'),
                       ('invalid_projection','(step (fieldInput [1]) (.field 2 1 2)).isNone'),
                       ('division_by_zero','(step empty (.arithmetic 1 .div 64 (.lit 1) (.lit 0))).isNone'),
                       ('overflow_assertion','(run [(0, ⟨[.overflow 1 .mul 64 (.lit (2^64)) (.lit 2)], .assertNoOverflow 1 1⟩), (1, ⟨[.resultConst .retry], .ret⟩)] empty).isNone'),
                       ('missing_return','(run [(0, ⟨[], .ret⟩)] empty).isNone'),
                       ('fuel_exhausted','(run [(0, ⟨[], .jump 0⟩)] empty).isNone')]:
        guard(label,[],True,expr)
    return '\n'.join(lines+['','end AxiomInfer.L4Campaign.Round99','']),json.dumps(dict(schema_version=1,reviewed_mir_sha256=MIR_SHA,bodies={k:hashlib.sha256(t.encode()).hexdigest() for k,t in bodies.items()},cases=cases),indent=2,sort_keys=True,ensure_ascii=False)+'\n'


def main():
    bodies=body_texts()
    (ROOT/SYNTAX).write_text(syntax_source(bodies),encoding='utf-8')
    (ROOT/BODIES).write_text(body_source(bodies),encoding='utf-8')
    code,data=build()
    (ROOT/TEST).write_text(code,encoding='utf-8')
    (ROOT/DATA).write_text(data,encoding='utf-8')


if __name__=='__main__':
    main()

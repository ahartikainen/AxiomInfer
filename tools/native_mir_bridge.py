"""Bind the actual emitted release MIR to reviewed typed word models.

This extends the Round 93 inventory from three matched bodies to the whole
pinned release MIR file. Exact text matching and the manual MIR abstraction
are trusted. Compiler semantics, pointer provenance, iterator/library bodies,
FFI and machine-code refinement are NOT established by this receipt.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

from . import native_foundation_audit as foundation
from . import round96_cases as cases
from . import hosted_pre_rust as hosted

ROOT = cases.ROOT
TEMPLATE = Path('verification/round96/reviewed-native.mir')
RECEIPT = 'mir-bridge-report.json'
SUITE = 'round96-mir-bridge'
# Each mapping has a manually reviewed semantic translation. These names are
# checked against the exact hosted suite's theorem inventory; a matched body
# alone is never reported as a verified Lean theorem or native L4 certificate.
CONTRACTS = {
    'add64': ('AxiomInfer.NativeReference.mirChecked .add', ['mir_signed_add']),
    'sub64': ('AxiomInfer.NativeReference.mirChecked .sub', ['mir_signed_sub']),
    'mul64': ('AxiomInfer.NativeReference.mirChecked .mul', ['mir_signed_mul']),
    'mh64': ('mirMh', ['mir_mh_refines']),
    'pack_pair': ('mirPack', ['mir_pack_refines', 'mir_pack_exact', 'add_unchecked_exact']),
    'bounded_rank': ('mirRank', ['mir_rank_refines', 'rank_cutoff_mir_safe', 'rank_cast_mir_exact']),
    'select_rank': ('mirScanFrom 0', ['mir_select_refines', 'mir_scan_refines', 'mir_scan_subtraction_exact']),
    'encode_address': ('mirEncode', ['encoder_guard_unreachable', 'mir_encoder_steps', 'mir_encode_refines']),
    'decode_address': ('mirDecode', ['mir_decode_refines', 'mir_codec_roundtrip', 'mir_codec_reverse']),
    'resample_one': ('mirResample', ['mir_resample_refines', 'mir_accumulate_refines']),
}
LIMITATIONS = [
    'The exact full MIR file matcher and handwritten translation to typed Lean models are trusted; this is not independently verified extraction.',
    'Rust compiler/lowering, core intrinsics, ABI, memory provenance, array and slice layout, and iterator implementation are not verified.',
    'Slice theorems assume valid immutable slices with length below 2^64 and the abstract list/count iterator law; they do not prove that library law.',
    'No PRNG, IEEE rounding, AxiomAD provider, complete inference algorithm, or native L4 gate is certified.',
]


def bodies(text):
    """Exactly one whole function body for each frozen public function."""
    result = {}
    if set(CONTRACTS) != set(foundation.plan.FUNCTIONS):
        raise ValueError('native function inventory changed')
    for name in CONTRACTS:
        found = re.findall(r'(?ms)^fn '+re.escape(name)+r'\(.*?^}', text)
        if len(found) != 1:
            raise ValueError('missing or duplicate MIR body: '+name)
        result[name] = found[0]
    return result


def compare(actual, template):
    """No token normalization, partial pattern match, or ignored block."""
    before = bodies(template.decode('utf-8'))
    after = bodies(actual.decode('utf-8'))
    for name in CONTRACTS:
        if before[name] != after[name]:
            raise ValueError('unreviewed full MIR function body: '+name)
    # Also bind allocation constants, discriminants, derived implementations
    # and any compiler-emitted text outside the named public bodies.
    if actual != template:
        raise ValueError('unreviewed MIR module text outside matched bodies')
    return {name: hosted.text_sha(body) for name, body in after.items()}


def expected(directory, current):
    native = foundation.verify(directory, current)
    actual = (directory/'native.mir').read_bytes()
    hashes = compare(actual, (ROOT/TEMPLATE).read_bytes())
    plan, _, _ = hosted.make_plan(SUITE)
    declared = set(plan['theorems'])
    links = {name: {'model': model if model.startswith('AxiomInfer.') else cases.PREFIX + model,
                    'theorems': [cases.PREFIX+n for n in names],
                    'mir_body_sha256': hashes[name],
                    'status':'exact_body_match_to_reviewed_abstraction'}
             for name, (model, names) in CONTRACTS.items()}
    if any(not set(row['theorems']) <= declared for row in links.values()):
        raise ValueError('MIR bridge theorem inventory mismatch')
    return {'schema_version':1, 'identity':current,
            'status':'matched_reviewed_mir', 'native_l4':0,
            'reference_model_only':True,
            'mir_sha256':hosted.digest(directory/'native.mir'),
            'reviewed_mir_sha256':hosted.digest(ROOT/TEMPLATE),
            'bridge_source_sha256':hosted.digest(Path(__file__)),
            'native_report_sha256':hosted.digest(directory/'native-report.json'),
            'native_conformance_vectors':native['vectors'],
            'lean_suite':SUITE, 'lean_plan':plan,
            'functions':links, 'limitations':LIMITATIONS}


def audit(directory):
    current = hosted.identity()
    try:
        report = expected(directory, current)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        report = {'schema_version':1, 'identity':current,
                  'status':'incomplete','native_l4':0,'error':str(exc)}
    hosted.write(directory/RECEIPT, report)
    print(json.dumps({k:v for k,v in report.items() if k != 'lean_plan'}, sort_keys=True))
    return report


def verify(directory, current):
    report = json.loads((directory/RECEIPT).read_text(encoding='utf-8'))
    if report != expected(directory, current):
        raise ValueError('MIR bridge receipt drift')
    return {'status':report['status'], 'template_matches':len(report['functions']),
            'full_module_match':True, 'lean_suite':report['lean_suite'], 'native_l4':0,
            'reference_model_only':True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native-dir', type=Path, required=True)
    args = parser.parse_args()
    return int(audit(args.native_dir)['status'] != 'matched_reviewed_mir')

if __name__ == '__main__':
    raise SystemExit(main())

#!/usr/bin/env python3
"""Fresh, bounded Actions replay of registered guards and staged references.

Each suite owns its entire repository import closure. Only the pinned Lean and
Mathlib package cache is shared with the environment. The collector checks
source-bound receipts, never external compiled objects. Incremental reuse
validates an original receipt against its historical and current plans.
Passing here never promotes a reference or native L4 gate.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

from . import audit_pre_rust as pre
from . import proof_batch as pb
from . import audit_warmup_reference as warmup
from . import audit_finite_reference as finite
from . import audit_vi_reference as vi
from . import audit_consolidated_reference as consolidated
from . import audit_adaptive_reference as adaptive
from . import audit_round86 as round86
from . import beta_reference_cases as beta
from . import native_foundation_cases as native_foundation
from . import round95_cases as round95
from . import round96_cases as round96
from . import round98_cases as round98
from . import round99_cases as round99
from . import review_acceptance as acceptance
from . import replay_pre_rust_shards as replay
from . import vi_diagnostic
from .live_process import run_logged

ROOT = pre.ROOT
REGISTERED = replay.PENDING
# Reuse the existing generators, theorem inventories and axiom policy. No
# fixture values or reference theorem definitions are changed by this audit.
REFERENCES = {
    'round82': (warmup.fixtures, (warmup.SOURCE,), 'AxiomInfer.WarmupReference.'),
    'round83': (finite.fixtures, (finite.SOURCE,), finite.PREFIX),
    'round84': (vi.fixtures, vi.SOURCES, vi.PREFIX),
    'round85': (consolidated.fixtures, consolidated.SOURCES, consolidated.PREFIX),
    'round85-adaptive': (adaptive.fixtures, (adaptive.MODULE,), consolidated.PREFIX),
    'round86': (round86.cases, round86.SOURCES, consolidated.PREFIX),
    'round89-beta': (beta, (Path('AxiomInferPreRustReference/BetaEvidence.lean'),), consolidated.PREFIX),
    'round93-native-reference': (native_foundation, (Path('AxiomInferNativeReference/Foundation.lean'),), 'AxiomInfer.NativeReference.'),
    'round95-l4-contracts': (round95, round95.SOURCES, round95.PREFIX),
    'round96-mir-bridge': (round96, round96.SOURCES, round96.PREFIX),
    'round98-checked-mir': (round98, round98.SOURCES, round98.PREFIX),
    'round99-word-mir': (round99, round99.SOURCES, round99.PREFIX),
}
SUITES = (*REGISTERED, *REFERENCES)
SHARD_SIZE = 4
CASE = re.compile(r'^-- ([a-z][a-z0-9-]*-\d+):')
WORKFLOW = Path('.github/workflows/development-audit.yml')
DRIVER = Path('tools/hosted_pre_rust.py')
LOCKS = (Path('lean-toolchain'), Path('lakefile.lean'), Path('lake-manifest.json'))


def digest(path):
    return pb.digest(path)


def text_sha(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def write(path, data):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    tmp.replace(path)


def module_name(path):
    return '.'.join(path.with_suffix('').parts)


def imports(text):
    return [mod for line in re.findall(r'(?m)^import[ \t]+([^\n]+)', text)
            for mod in line.split('--', 1)[0].split()]


def make_plan(suite, registry=None):
    if suite not in SUITES:
        raise ValueError('unknown suite: ' + suite)
    registry = pre.check(ROOT) if registry is None else registry
    sources = []
    names = []
    extra = []
    if suite in REGISTERED:
        row = registry['groups'][suite]
        fixture = Path(row['path'])
        code = (ROOT / fixture).read_text(encoding='utf-8')
        parts = list(replay.shards(code, 1 if suite == 'VIRun' else SHARD_SIZE))
        if digest(ROOT / fixture) != row['sha256'] or sum(len(ids) for ids, _ in parts) != row['case_count']:
            raise ValueError('registered fixture drift: ' + suite)
        if suite == 'VIRun':
            # The original expected values and guard expressions are unchanged;
            # Audit both the historical eager equivalence and the explicit
            # packed-data equivalence, including complete schedules and failure.
            sources = [Path('AxiomInferVIReference/EagerStochastic.lean'),
                       Path('AxiomInferVIReference/PackedStochastic.lean')]
            names = ['AxiomInfer.VIReference.' + n for p in sources
                     for n in warmup.theorem_names((ROOT / p).read_text(encoding='utf-8'))]
            if not names or len(names) != len(set(names)):
                raise ValueError('VI theorem inventory mismatch')
    else:
        generator, sources, prefix = REFERENCES[suite]
        fixture = Path(generator.TEST).resolve().relative_to(ROOT) if Path(generator.TEST).is_absolute() else Path(generator.TEST)
        data = Path(generator.DATA).resolve().relative_to(ROOT) if Path(generator.DATA).is_absolute() else Path(generator.DATA)
        code, expected_data = generator.build()
        if (ROOT / fixture).read_text(encoding='utf-8') != code or (ROOT / data).read_text(encoding='utf-8') != expected_data:
            raise ValueError('reference fixture drift: ' + suite)
        ids = [m.group(1) for line in code.splitlines() if (m := CASE.match(line))]
        if (ids != [c['id'] for c in json.loads(expected_data)['cases']]
                or len(ids) != len(set(ids)) or len(ids) != len(re.findall(r'(?m)^#guard ', code))):
            raise ValueError('reference guard inventory mismatch: ' + suite)
        # Prior reference guards run as one complete source file, with a much
        # longer process budget. Registered heavy cases use exact small shards.
        parts = [(ids, code)]
        for path in sources:
            source = (ROOT / path).read_text(encoding='utf-8')
            names.extend(prefix + n for n in warmup.theorem_names(source))
        if not names or len(names) != len(set(names)):
            raise ValueError('reference theorem inventory mismatch: ' + suite)
        extra = [data, Path(generator.__file__).resolve().relative_to(ROOT)]
    modules = [module_name(p) for p in sources]
    deps = pre.dependency_plan(ROOT, [*imports(code), *modules])
    if suite in REGISTERED:
        recorded = {d['module']: d for d in registry['dependency_plan']}
        if any(recorded.get(d['module']) != d for d in deps):
            raise ValueError('registered dependency drift: ' + suite)
    # Include the runner/fixture helpers and pins in the same source identity.
    inputs = [fixture, *extra, *LOCKS, WORKFLOW, DRIVER, pre.REGISTRY,
              Path('tools/replay_pre_rust_shards.py'), Path('tools/audit_warmup_reference.py'),
              Path('tools/audit_pre_rust.py'), Path('tools/proof_batch.py'),
              Path('tools/review_acceptance.py'), acceptance.MANIFEST,
              Path('tools/live_process.py'), Path('tools/vi_diagnostic.py'),
              Path('tools/vi_trace_template.lean'),
              *(Path(d['path']) for d in deps)]
    axiom_source = ('\n'.join('import ' + m for m in modules) + '\n' +
                    '\n'.join('#print axioms ' + n for n in names) + '\n') if names else None
    plan = {'suite': suite, 'registered': suite in REGISTERED,
            'source_sha256': {p.as_posix(): digest(ROOT / p) for p in inputs},
            'dependencies': deps, 'fixture': fixture.as_posix(),
            'shards': [{'id': f'{i:04d}', 'case_ids': ids, 'sha256': text_sha(text)}
                       for i, (ids, text) in enumerate(parts)],
            'theorems': names, 'axiom_source_sha256': text_sha(axiom_source) if names else None}
    if suite == 'VIRun':
        for shard, (ids, text) in zip(plan['shards'], parts, strict=True):
            shard['diagnostic_sha256'] = text_sha(vi_diagnostic.source(text, ids[0]))
    return plan, [text for _, text in parts], axiom_source


def expected_toolchain():
    lock = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))
    pins = {p['name']: p['rev'] for p in lock['packages']}
    if pins != {'mathlib': warmup.MATHLIB_REVISION, **warmup.PACKAGE_REVISIONS}:
        raise ValueError('unexpected pinned package inventory')
    return {'lean_revision': warmup.LEAN_REVISION, 'packages': pins}


def identity():
    commit = pb.git(ROOT, 'rev-parse', 'HEAD')
    if os.environ.get('GITHUB_SHA', commit) != commit:
        raise ValueError('workflow checkout mismatch')
    return {'commit': commit, 'run_id': os.environ.get('GITHUB_RUN_ID', 'local'),
            'attempt': int(os.environ.get('GITHUB_RUN_ATTEMPT', '1'))}


def axiom_inventory(text, names):
    actual = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        name, raw = match.groups()
        axioms = set(a.strip() for a in raw.split(',')) if raw else set()
        if name in actual or not axioms <= warmup.ALLOWED_AXIOMS:
            raise ValueError('unexpected or duplicate axiom dependency: ' + name)
        actual[name] = sorted(axioms)
    if set(actual) != set(names):
        raise ValueError('incomplete or unexpected axiom inventory')
    return actual


def verify_hosted_toolchain():
    pins = pb.verify_toolchain(ROOT)
    # The replay uses the direct Lean executable, not Lake's executable.
    # Check that both refer to the same pinned kernel.
    direct_rev = subprocess.check_output(['lean', '--githash'], cwd=ROOT, text=True, timeout=30).strip()
    if pins != expected_toolchain() or direct_rev != pins['lean_revision']:
        raise ValueError('toolchain drift')
    return pins


def hosted_environment(build):
    package_root = ROOT / '.lake/packages'
    if not (package_root / 'mathlib/.lake/build/lib/lean/Mathlib').is_dir():
        raise ValueError('Mathlib compiled cache is missing')
    env = dict(os.environ)
    # Only the fresh project closure and pinned package builds are visible.
    env['LEAN_PATH'] = os.pathsep.join([str(build), *(
        str(package_root / name / '.lake/build/lib/lean') for name in expected_toolchain()['packages'])])
    env['LEAN_NUM_THREADS'] = '1'
    return env


def run_suite(suite, out, budget_seconds=18000, module_timeout=2400, guard_timeout=2400, diagnostic_timeout=180):
    if min(budget_seconds, module_timeout, guard_timeout, diagnostic_timeout) < 1:
        raise ValueError('timeouts must be positive')
    out = out.resolve()
    plan, texts, axiom_source = make_plan(suite)
    out.mkdir(parents=True, exist_ok=False)
    build, logs, derived = (out / n for n in ('olean', 'logs', 'shards'))
    for p in (build, logs, derived):
        p.mkdir()
    report = {'schema_version': 1, 'identity': identity(), 'plan': plan,
              'status': 'incomplete', 'modules': {}, 'shards': {}, 'diagnostics': {},
              'axiom_audit': None, 'reference_only': True,
              'ready_for_full_rust': False, 'native_l4': 0}
    target = out / 'report.json'
    def save():
        write(target, report)
    save()
    deadline = time.monotonic() + budget_seconds
    cmd = ['lean', '--root=' + str(ROOT), '-j', '1']
    def execute(args, key, limit):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError('suite wall-clock budget exhausted')
        log = logs / (key + '.log')
        start = time.monotonic()
        rc = run_logged(cmd + args, cwd=ROOT, env=env, log=log,
                        timeout=min(remaining, limit), label=suite + ' ' + key)
        result = {'returncode': rc, 'seconds': round(time.monotonic() - start, 3), 'log_sha256': digest(log)}
        print(suite, key, rc, result['seconds'], flush=True)
        return result
    try:
        report['toolchain'] = verify_hosted_toolchain()
        save()
        env = hosted_environment(build)
        for dep in plan['dependencies']:
            name = dep['module']
            source = ROOT / dep['path']
            if digest(source) != dep['sha256']:
                raise ValueError('source drift: ' + name)
            dest = (build / dep['path']).with_suffix('.olean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            # Keep the existing warning policy for historical core modules.
            flags = [] if name.startswith('AxiomInfer.') else ['-DwarningAsError=true']
            row = execute(flags + ['-o', str(dest), str(source)], 'module-' + name, module_timeout)
            row['source_sha256'] = dep['sha256']
            if row['returncode'] == 0:
                if not dest.is_file():
                    row['returncode'] = 1
                else:
                    row['artifacts'] = {p.relative_to(build).as_posix(): digest(p)
                                        for p in sorted(dest.parent.glob(dest.name + '*')) if p.is_file()}
            report['modules'][name] = row
            save()
            if row['returncode'] != 0:
                raise RuntimeError('dependency build failed: ' + name)
        for shard, text in zip(plan['shards'], texts, strict=True):
            key = shard['id']
            source = derived / (key + '.lean')
            source.write_text(text, encoding='utf-8')
            print(f"GUARD {suite} {key} cases={','.join(shard['case_ids'])}", flush=True)
            result = execute(['-DwarningAsError=true', str(source)], 'guard-' + key, guard_timeout)
            report['shards'][key] = {**result, 'source_sha256': digest(source)}
            save()  # A failing shard must not prevent independent later guards.
        # Prioritize the original guards and axiom audit over diagnostics. The
        # latter are never used as passing evidence, even if their predicate holds.
        if axiom_source is not None:
            source = out / 'Axioms.lean'
            source.write_text(axiom_source, encoding='utf-8')
            row = execute(['-DwarningAsError=true', str(source)], 'axioms', module_timeout)
            report['axiom_audit'] = {**row, 'source_sha256': digest(source)}
            save()
            if row['returncode'] == 0:
                report['axiom_audit']['inventory'] = axiom_inventory((logs / 'axioms.log').read_text(encoding='utf-8'), plan['theorems'])
                save()
        if suite == 'VIRun':
            for shard, text in zip(plan['shards'], texts, strict=True):
                key = shard['id']
                rc = report['shards'].get(key, {}).get('returncode')
                if rc is None or rc == 0:
                    continue
                if deadline - time.monotonic() <= 1:
                    break
                source = derived / ('trace-' + key + '.lean')
                source.write_text(vi_diagnostic.source(text, shard['case_ids'][0]), encoding='utf-8')
                print(f"DIAGNOSTIC {shard['case_ids'][0]} (not guard evidence)", flush=True)
                row = execute(['-DwarningAsError=true', '--run', str(source)], 'trace-' + key, diagnostic_timeout)
                report['diagnostics'][key] = {**row, 'source_sha256': digest(source)}
                save()
    except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as exc:
        report['error'] = str(exc)
    finally:
        # Also validate partial receipts on controlled timeouts/failures. A
        # killed process may leave logs, but without this check the collector
        # will not promote their counts to verified evidence.
        try:
            if (report.get('toolchain') != expected_toolchain() or make_plan(suite)[0] != plan
                    or identity() != report['identity'] or verify_hosted_toolchain() != expected_toolchain()):
                raise ValueError('audit context changed or toolchain not verified')
            report['context_rechecked'] = True
        except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as exc:
            report['context_error'] = str(exc)
        if (report.get('context_rechecked') is True and 'error' not in report
                and len(report['modules']) == len(plan['dependencies'])
                and all(r['returncode'] == 0 for r in report['modules'].values())
                and len(report['shards']) == len(plan['shards'])
                and all(r['returncode'] == 0 for r in report['shards'].values())
                and (axiom_source is None or 'inventory' in (report['axiom_audit'] or {}))):
            report['status'] = 'passed'
        save()
    return report


def verify_report(suite, directory, current, registry=None):
    """Check only this run's receipts. No imported olean is executed here."""
    return verify_report_context(suite, directory, current, make_plan(suite, registry))


def verify_report_context(suite, directory, current, plan_context):
    """Verify exact receipt against an independently established plan and origin."""
    plan, texts, axiom_source = plan_context
    report = json.loads((directory / 'report.json').read_text(encoding='utf-8'))
    origin = report['identity']
    if (report['schema_version'] != 1 or report['plan'] != plan
            or origin['commit'] != current['commit'] or origin['run_id'] != current['run_id']
            or type(origin['attempt']) is not int or not 1 <= origin['attempt'] <= current['attempt']
            or report['reference_only'] is not True or report['ready_for_full_rust'] is not False
            or report['native_l4'] != 0 or report['status'] not in ('passed', 'incomplete')):
        raise ValueError('receipt context mismatch')
    if report.get('toolchain') != expected_toolchain() or report.get('context_rechecked') is not True:
        raise ValueError('missing toolchain evidence or final context check')
    def log_ok(row, key):
        if type(row['returncode']) is not int or digest(directory / 'logs' / (key + '.log')) != row['log_sha256']:
            raise ValueError('invalid or altered log: ' + key)
        return row['returncode'] == 0
    deps = {d['module']: d for d in plan['dependencies']}
    if not set(report['modules']) <= set(deps):
        raise ValueError('unexpected module receipt')
    passed_modules = set()
    for name, row in report['modules'].items():
        dep = deps[name]
        if row['source_sha256'] != dep['sha256']:
            raise ValueError('module source mismatch')
        if log_ok(row, 'module-' + name):
            artifact = Path(dep['path']).with_suffix('.olean').as_posix()
            if not re.fullmatch(r'[0-9a-f]{64}', row.get('artifacts', {}).get(artifact, '')):
                raise ValueError('missing compiled module receipt')
            passed_modules.add(name)
    if (report['shards'] or report['axiom_audit']) and passed_modules != set(deps):
        raise ValueError('guard or axiom receipt without complete dependency build')
    expected_shards = {s['id']: (s, text) for s, text in zip(plan['shards'], texts, strict=True)}
    if not set(report['shards']) <= set(expected_shards):
        raise ValueError('unexpected guard shard')
    passed_ids, failed_ids = [], []
    for key, row in report['shards'].items():
        shard, text = expected_shards[key]
        path = directory / 'shards' / (key + '.lean')
        if path.read_text(encoding='utf-8') != text or row['source_sha256'] != shard['sha256']:
            raise ValueError('guard source mismatch')
        (passed_ids if log_ok(row, 'guard-' + key) else failed_ids).extend(shard['case_ids'])
    diagnostics = report.get('diagnostics', {})
    if not set(diagnostics) <= set(expected_shards) or (diagnostics and suite != 'VIRun'):
        raise ValueError('unexpected diagnostic receipt')
    for key, row in diagnostics.items():
        shard, text = expected_shards[key]
        expected = vi_diagnostic.source(text, shard['case_ids'][0])
        path = directory / 'shards' / ('trace-' + key + '.lean')
        if path.read_text(encoding='utf-8') != expected or row['source_sha256'] != shard['diagnostic_sha256']:
            raise ValueError('diagnostic source mismatch')
        log_ok(row, 'trace-' + key)
    vi_cases = {}
    if suite == 'VIRun':
        for key, (shard, _) in expected_shards.items():
            guard = report['shards'].get(key)
            row = diagnostics.get(key)
            case = {'status': 'not_run' if guard is None else
                    'passed' if guard['returncode'] == 0 else
                    'timeout' if guard['returncode'] == 124 else 'failed',
                    'seconds': None if guard is None else guard['seconds']}
            if row is not None:
                markers = [line for line in (directory / 'logs' / ('trace-' + key + '.log')).read_text(
                    encoding='utf-8', errors='replace').splitlines()
                    if line.startswith(('START ', 'ITERATION ', 'BEGIN ', 'END ', 'REJECT ', 'FINAL '))]
                case.update(diagnostic_returncode=row['returncode'], diagnostic_seconds=row['seconds'],
                            diagnostic_last_marker=markers[-1] if markers else None)
            vi_cases[shard['case_ids'][0]] = case
    checked_names = []
    row = report['axiom_audit']
    if row is not None:
        if (axiom_source is None or (directory / 'Axioms.lean').read_text(encoding='utf-8') != axiom_source
                or row['source_sha256'] != plan['axiom_source_sha256']):
            raise ValueError('axiom source mismatch')
        if log_ok(row, 'axioms'):
            inventory = axiom_inventory((directory / 'logs/axioms.log').read_text(encoding='utf-8'), plan['theorems'])
            if inventory != row.get('inventory'):
                raise ValueError('axiom inventory mismatch')
            checked_names = list(inventory)
    all_ids = [case for shard in plan['shards'] for case in shard['case_ids']]
    complete = (report['status'] == 'passed' and report.get('context_rechecked') is True
                and passed_modules == set(deps) and set(passed_ids) == set(all_ids)
                and set(checked_names) == set(plan['theorems']))
    if report['status'] == 'passed' and not complete:
        raise ValueError('incomplete purported success')
    return {'status': 'passed' if complete else 'incomplete', 'attempt': origin['attempt'],
            'cases': len(all_ids), 'passed_cases': len(passed_ids), 'passed_ids': sorted(passed_ids),
            'failed_or_timed_out_shard_ids': sorted(failed_ids),
            'not_run_ids': sorted(set(all_ids) - set(passed_ids) - set(failed_ids)),
            'theorems': len(plan['theorems']), 'checked_theorems': len(checked_names),
            'checked_names': sorted(checked_names),
            'diagnostics': {expected_shards[k][0]['case_ids'][0]: r['returncode'] for k, r in diagnostics.items()},
            'vi_cases': vi_cases,
            'error': report.get('error')}


def collect(directory, out):
    from . import incremental_pre_rust as incremental
    current, registry = identity(), pre.check(ROOT)
    results = {}
    plans = {}
    prefix = 'AxiomInfer-pre-rust-' + current['run_id'] + '-'
    for suite in SUITES:
        plan = make_plan(suite, registry)[0]
        plans[suite] = plan
        try:
            results[suite] = incremental.verify_current(suite, directory / (prefix + suite), current, registry)
        except incremental.ERRORS as exc:
            results[suite] = {'status': 'missing_or_invalid', 'cases': sum(len(s['case_ids']) for s in plan['shards']),
                              'passed_cases': 0, 'theorems': len(plan['theorems']), 'checked_theorems': 0,
                              'error': str(exc)}
    jobs = {k: os.environ[k] for k in ('MATRIX_RESULT', 'REGRESSION_RESULT') if k in os.environ}
    if current['run_id'] != 'local' and set(jobs) != {'MATRIX_RESULT', 'REGRESSION_RESULT'}:
        raise ValueError('missing workflow job results')
    report = {'identity': current, 'status': 'passed' if all(r['status'] == 'passed' for r in results.values())
              and all(result == 'success' for result in jobs.values()) else 'incomplete',
              'workflow_jobs': jobs,
              'suites': results, 'registered_cases': sum(results[s]['cases'] for s in REGISTERED),
              'registered_passed': sum(results[s]['passed_cases'] for s in REGISTERED),
              'reference_cases': sum(results[s]['cases'] for s in REFERENCES),
              'reference_passed': sum(results[s]['passed_cases'] for s in REFERENCES),
              'reference_theorems': sum(results[s]['theorems'] for s in SUITES),
              'checked_theorems': sum(results[s]['checked_theorems'] for s in SUITES),
              'audit_mode': os.environ.get('AUDIT_MODE', 'incremental'),
              'reused_suites': [s for s, r in results.items() if r.get('execution') == 'reused'],
              'fresh_suites': [s for s, r in results.items() if r.get('execution') == 'fresh'],
              'reused_cases': sum(r['passed_cases'] for r in results.values() if r.get('execution') == 'reused'),
              'reused_theorems': sum(r['checked_theorems'] for r in results.values() if r.get('execution') == 'reused'),
              'open_pre_rust_gates': registry['open_pre_rust_gates'], 'deferred_case_count': registry['deferred_case_count'],
              'ready_for_full_rust': False, 'native_l4': 0}
    out.mkdir(parents=True, exist_ok=True)
    reviewed = acceptance.evaluate(plans, results)
    write(out / 'acceptance.json', reviewed)
    report['acceptance_review'] = reviewed['counts']
    write(out / 'summary.json', report)
    lines = ['## Pre-Rust consolidated audit', '', '| Suite | Result | Execution | Guards | Theorems | Origin run |', '|---|---|---|---:|---:|---|']
    for suite, r in results.items():
        origin = r.get('origin', {})
        lines.append(f"| {suite} | {r['status']} | {r.get('execution', '-')} | {r['passed_cases']}/{r['cases']} | {r['checked_theorems']}/{r['theorems']} | {origin.get('run_id', '-')} / {origin.get('attempt', '-')} |")
    lines.extend(['', f"Workflow jobs: {', '.join(k + '=' + v for k, v in jobs.items()) or 'local collection'}",
                  f"Registered heavy guards: {report['registered_passed']}/{report['registered_cases']}",
                  f"Reference guards: {report['reference_passed']}/{report['reference_cases']}",
                  f"Reference theorem axiom audits: {report['checked_theorems']}/{report['reference_theorems']}",
                  f"Reused: {report['reused_cases']} guards, {report['reused_theorems']} theorem audits ({len(report['reused_suites'])} suites).",
                  'Fresh passing guards: ' + str(report['registered_passed'] + report['reference_passed'] - report['reused_cases']),
                  'Fresh theorem audits: ' + str(report['checked_theorems'] - report['reused_theorems']),
                  f"Deferred acceptance cases: {report['deferred_case_count']}; open reference/numerical gates: {report['open_pre_rust_gates']}.",
                  'Acceptance review: ' + ', '.join(k + '=' + str(v) for k,v in reviewed['counts'].items()),
                  'This is scoped reference evidence; native L4 remains unclaimed.'])
    cases = results.get('VIRun', {}).get('vi_cases', {})
    if cases:
        lines.extend(['', '### Exact VI guards and non-certifying diagnostics', '',
                      '| Case | Guard | Seconds | Diagnostic exit | Last diagnostic marker |',
                      '|---|---|---:|---:|---|'])
        for case, row in sorted(cases.items()):
            marker = (row.get('diagnostic_last_marker') or '-').replace('|', '/').replace('`', "'")
            lines.append(f"| {case} | {row['status']} | {row['seconds']} | {row.get('diagnostic_returncode', '-')} | {marker} |")
    text = '\n'.join(lines) + '\n'
    (out / 'summary.md').write_text(text, encoding='utf-8')
    if os.environ.get('GITHUB_STEP_SUMMARY'):
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a', encoding='utf-8') as stream:
            stream.write(text)
    print(text)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run'); r.add_argument('--suite', choices=SUITES, required=True); r.add_argument('--out', type=Path, required=True)
    r.add_argument('--budget-seconds', type=int, default=18000); r.add_argument('--module-timeout', type=int, default=2400); r.add_argument('--guard-timeout', type=int, default=2400)
    r.add_argument('--diagnostic-timeout', type=int, default=180)
    c = sub.add_parser('collect'); c.add_argument('--artifacts', type=Path, required=True); c.add_argument('--out', type=Path, required=True)
    c.add_argument('--allow-incomplete', action='store_true', help='collect evidence without making the verification-gate decision')
    args = parser.parse_args()
    report = (run_suite(args.suite, args.out, args.budget_seconds, args.module_timeout, args.guard_timeout, args.diagnostic_timeout)
              if args.command == 'run' else collect(args.artifacts, args.out))
    return int(report['status'] != 'passed' and not getattr(args, 'allow_incomplete', False))


if __name__ == '__main__':
    raise SystemExit(main())

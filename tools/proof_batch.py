#!/usr/bin/env python3
"""AxiomInfer's incremental, exploratory Lean proof batch (stdlib only).

Plans fixed source templates, keeps dependency components on one shard, runs
committed candidates and records kernel axiom evidence. No maturity promotion.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
import time
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_BANK = 'research/proof-batches/round50-bank.json'
DEFAULT_PROGRESS = 'research/proof-batches/progress.json'
LEAN_REV = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
ALLOWED = {'Classical.choice', 'Quot.sound', 'propext'}
ID = re.compile(r'[a-z0-9][a-z0-9-]*\Z')
NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z')
SLOT = re.compile(r'(?m)^([ \t]*)\{\{([A-Z][A-Z0-9_]*)\}\}[ \t]*$')
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def canonical(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode()


def sha(x):
    return hashlib.sha256(x).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def write(path, x):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(x, ensure_ascii=False, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    tmp.replace(path)


def inside(root, path):
    p = (root / path).resolve()
    if not p.is_relative_to(root.resolve()) or not p.is_file():
        raise ValueError(f'not a file inside repository: {path}')
    return p


def git(root, *args):
    return subprocess.check_output(['git', *args], cwd=root, text=True).strip()


def context(root=ROOT):
    # Deliberately conservative: changing library source, toolchain, locks or
    # the proof runner invalidates old results; adding bank problems does not.
    paths = sorted([*root.glob('AxiomInfer/**/*.lean'), *[root / s for s in (
        'AxiomInfer.lean', 'lean-toolchain', 'lakefile.lean', 'lake-manifest.json',
        'tools/proof_batch.py', 'tools/audit_proofs.py')]])
    hashes = {p.relative_to(root).as_posix(): digest(p) for p in paths}
    return sha(canonical(hashes)), hashes


def render(template, candidate):
    slots = [m.group(2) for m in SLOT.finditer(template)]
    if not slots or len(slots) != len(set(slots)) or set(slots) != set(candidate):
        raise ValueError('candidate must supply every distinct proof slot exactly once')
    def replace(m):
        body = candidate[m.group(2)]
        if not isinstance(body, str) or not body.strip():
            raise ValueError('empty proof body')
        return '\n'.join(m.group(1) + line if line.strip() else '' for line in body.splitlines())
    return SLOT.sub(replace, template)


def load_bank(path, root=ROOT):
    bank = read(inside(root, path))
    if bank.get('schema_version') != 1 or not ID.fullmatch(bank['batch_id']):
        raise ValueError('invalid bank schema or batch ID')
    problems = {}
    modules, theorems = set(), set()
    for p in bank['problems']:
        pid, module = p['id'], p['module']
        if not ID.fullmatch(pid) or pid in problems or not NAME.fullmatch(module) or module in modules:
            raise ValueError(f'duplicate or invalid ID/module: {pid} {module}')
        if (root / (module.replace('.', '/') + '.lean')).exists():
            raise ValueError(f'batch module shadows library: {module}')
        targets = p['theorems']
        if (not targets or len(set(targets)) != len(targets) or
                any(not NAME.fullmatch(t) or t in theorems for t in targets)):
            raise ValueError(f'duplicate or invalid theorem targets: {pid}')
        if not 1 <= p['timeout_seconds'] <= 14400:
            raise ValueError(f'invalid candidate timeout: {pid}')
        if len(set(p['depends_on'])) != len(p['depends_on']):
            raise ValueError(f'duplicate dependencies: {pid}')
        template = inside(root, p['template']).read_text(encoding='utf-8')
        # Exploratory templates use ordinary Lean imports and fixed declarations.
        imports = re.findall(r'(?m)^import\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$', template)
        candidates = {}
        for c in p['candidates']:
            cid = c['id']
            if not ID.fullmatch(cid) or cid in candidates:
                raise ValueError(f'duplicate or invalid candidate: {pid}/{cid}')
            source = render(template, c['proofs'])
            candidates[cid] = {'sha256': sha(source.encode()), 'source': source}
        if not candidates:
            raise ValueError(f'no candidates: {pid}')
        problems[pid] = dict(p, template_sha256=sha(template.encode()), imports=imports,
                             rendered=candidates)
        modules.add(module)
        theorems.update(targets)
    by_module = {p['module']: pid for pid, p in problems.items()}
    for pid, p in problems.items():
        if any(d not in problems for d in p['depends_on']):
            raise ValueError(f'unknown dependency: {pid}')
        if any(by_module[m] not in p['depends_on'] for m in p['imports'] if m in by_module):
            raise ValueError(f'undeclared batch import: {pid}')
    order, visiting = [], set()
    def visit(pid):
        if pid in order:
            return
        if pid in visiting:
            raise ValueError(f'dependency cycle: {pid}')
        visiting.add(pid)
        for d in problems[pid]['depends_on']:
            visit(d)
        visiting.remove(pid)
        order.append(pid)
    for pid in problems:
        visit(pid)
    for pid in order:
        p = problems[pid]
        # Fixed statement/template, candidates and transitive prerequisites.
        p['fingerprint'] = sha(canonical({
            'module': p['module'], 'theorems': p['theorems'], 'template': p['template_sha256'],
            'candidates': [(c, v['sha256']) for c, v in p['rendered'].items()],
            'dependencies': [(d, problems[d]['fingerprint']) for d in p['depends_on']]}))
    return bank, problems, order


def parse_audit(log, targets):
    found = {}
    for name, axioms in AXIOMS.findall(log):
        if name in targets:
            if name in found:
                raise ValueError(f'duplicate axiom report: {name}')
            found[name] = sorted({a.strip() for a in axioms.split(',') if a.strip()})
    if set(found) != set(targets):
        raise ValueError(f'missing axiom reports: {sorted(set(targets)-set(found))}')
    for name, axioms in found.items():
        if set(axioms) - ALLOWED:
            raise ValueError(f'unexpected axioms: {name}: {axioms}')
    return found


def proof_matches(p, record, ctx):
    try:
        return (record['status'] == 'proved' and record['context'] == ctx and
                record['fingerprint'] == p['fingerprint'] and
                record['source_sha256'] == p['rendered'][record['candidate']]['sha256'] and
                set(record['axioms']) == set(p['theorems']) and
                all(not (set(v)-ALLOWED) for v in record['axioms'].values()) and
                bool(re.fullmatch(r'[0-9a-f]{64}', record['log_sha256'])))
    except (KeyError, TypeError, AttributeError):
        return False


def partition(problems, order, selected, shards):
    # Connected dependency components cannot be split across workers.
    edges = {p: set(problems[p]['depends_on']) for p in selected}
    for p in selected:
        for d in problems[p]['depends_on']:
            edges[d].add(p)
    groups, unseen = [], set(selected)
    for p in order:
        if p not in unseen:
            continue
        stack, group = [p], set()
        while stack:
            q = stack.pop()
            if q not in unseen:
                continue
            unseen.remove(q)
            group.add(q)
            stack.extend(edges[q])
        groups.append([q for q in order if q in group])
    if not groups:
        return []
    buckets = [[] for _ in range(min(shards, len(groups)))]
    weights = [0] * len(buckets)
    weight = lambda g: sum(problems[q]['timeout_seconds'] for q in g)
    for group in sorted(groups, key=weight, reverse=True):
        i = min(range(len(buckets)), key=lambda j: (weights[j], j))
        buckets[i].extend(group)
        weights[i] += weight(group)
    return [{'id': i, 'problems': b} for i, b in enumerate(buckets)]


def make_plan(manifest=DEFAULT_BANK, progress=DEFAULT_PROGRESS, only='', shards=16,
              force=False, root=ROOT):
    if not 1 <= shards <= 32:
        raise ValueError('shards must be 1..32')
    bank, problems, order = load_bank(manifest, root)
    ctx, hashes = context(root)
    old = read(inside(root, progress)) if progress else {'schema_version': 1, 'proved': {}}
    if old.get('schema_version') != 1 or not isinstance(old.get('proved'), dict):
        raise ValueError('invalid proof ledger schema')
    prior = {pid: rec for pid, rec in old.get('proved', {}).items()
             if pid in problems and proof_matches(problems[pid], rec, ctx)}
    # Require valid transitive evidence even for skipped proofs.
    for pid in order:
        if pid in prior and any(d not in prior for d in problems[pid]['depends_on']):
            prior.pop(pid)
    requested = set(only.split(',')) if only else set(order)
    if not requested.issubset(problems):
        raise ValueError(f'unknown requested IDs: {requested-set(problems)}')
    wanted = {p for p in requested if force or p not in prior}
    selected = set(wanted)
    for p in reversed(order):
        if p in selected:
            selected.update(problems[p]['depends_on'])
    plan = {'schema_version': 1, 'batch_id': bank['batch_id'], 'manifest': manifest,
            'progress': progress, 'only': only, 'force': force, 'requested_shards': shards,
            'commit': git(root, 'rev-parse', 'HEAD'), 'context': ctx, 'context_inputs': hashes,
            'prior': prior, 'wanted': [p for p in order if p in wanted],
            'selected': [p for p in order if p in selected],
            'skipped': [p for p in order if p in prior and p not in selected],
            'problems': {pid: {'fingerprint': p['fingerprint'], 'module': p['module'],
                'theorems': p['theorems'], 'depends_on': p['depends_on'],
                'candidates': {c: v['sha256'] for c, v in p['rendered'].items()}}
                for pid, p in problems.items()},
            'shards': partition(problems, order, selected, shards)}
    plan['plan_id'] = sha(canonical(plan))
    return plan


def verify_plan(plan, root=ROOT):
    fresh = make_plan(plan['manifest'], plan['progress'], plan['only'], plan['requested_shards'],
                      plan['force'], root)
    if fresh != plan:
        raise ValueError('plan no longer matches checkout, proof context or inputs')


def execute(argv, log, timeout, root, env):
    start = time.monotonic()
    log.parent.mkdir(parents=True, exist_ok=True)
    if timeout <= 0:
        log.write_text('shard budget exhausted\n', encoding='utf-8')
        return {'returncode': None, 'timeout': True, 'seconds': 0, 'argv': argv}
    with log.open('wb') as f:
        proc = subprocess.Popen(argv, cwd=root, env=env, stdout=f, stderr=subprocess.STDOUT,
                                start_new_session=True)
        timed_out = False
        try:
            proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
    return {'returncode': proc.returncode, 'timeout': timed_out,
            'seconds': round(time.monotonic()-start, 3), 'argv': argv}


def verify_toolchain(root):
    rev = subprocess.check_output(['lake', 'env', 'lean', '--githash'], cwd=root, text=True).strip()
    if rev != LEAN_REV:
        raise ValueError(f'wrong Lean kernel revision: {rev}')
    lock = read(root / 'lake-manifest.json')
    revisions = {}
    for pkg in lock['packages']:
        path = (root / lock['packagesDir'] / pkg['name']).resolve()
        actual = git(path, 'rev-parse', 'HEAD')
        if actual != pkg['rev'] or git(path, 'status', '--porcelain', '--untracked-files=no'):
            raise ValueError(f'dependency drift: {pkg["name"]}')
        revisions[pkg['name']] = actual
    return {'lean_revision': rev, 'packages': revisions}


def run_shard(plan, shard, out, budget_seconds, root=ROOT):
    verify_plan(plan, root)
    if not 0 <= shard < len(plan['shards']) or budget_seconds <= 0:
        raise ValueError('invalid shard or budget')
    out.mkdir(parents=True, exist_ok=True)
    if (out/'summary.json').exists() or (out/'completed.json').exists():
        raise ValueError('refusing to overwrite previous evidence')
    selected = plan['shards'][shard]['problems']
    summary = {'plan_id': plan['plan_id'], 'context': plan['context'], 'commit': plan['commit'],
               'shard': shard, 'results': {p: {'status': 'not_run'} for p in selected}}
    write(out/'summary.json', summary)
    write(out/'plan.json', plan)
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '2')
    deadline = time.monotonic()+budget_seconds
    _, problems, _ = load_bank(plan['manifest'], root)
    modules = {p['module'] for p in problems.values()}
    try:
        write(out/'toolchain.json', verify_toolchain(root))
        with tempfile.TemporaryDirectory(prefix='axiominfer-proof-') as td:
            work = Path(td)
            accepted = work/'accepted'
            accepted.mkdir()
            env['LEAN_PATH'] = str(accepted)  # Lake prepends its pinned workspace paths.
            for pid in selected:
                p = problems[pid]
                directory = out/'problems'/pid
                directory.mkdir(parents=True, exist_ok=True)
                write(directory/'problem.json', {k:v for k,v in p.items() if k != 'rendered'})
                result = {'status': 'unresolved', 'fingerprint': p['fingerprint'], 'attempts': []}
                summary['results'][pid] = result
                if any(summary['results'][d]['status'] != 'proved' for d in p['depends_on']):
                    result['status'] = 'blocked'
                elif time.monotonic() >= deadline:
                    result['status'] = 'budget_exhausted'
                else:
                    imports = [m for m in p['imports'] if m.startswith('AxiomInfer.') and m not in modules]
                    if imports:
                        build = execute(['lake', 'build', *('+'+m+':olean' for m in imports)],
                                        directory/'build.log', max(0, deadline-time.monotonic()), root, env)
                        write(directory/'build.json', build)
                        if build['returncode'] != 0:
                            result['status'] = 'build_failed'
                    if result['status'] == 'unresolved':
                        for cid, c in p['rendered'].items():
                            ad = directory/cid
                            ad.mkdir()
                            src = ad/'candidate.lean'
                            src.write_text(c['source'], encoding='utf-8')
                            # No candidate can alter the audited theorem statement slots except
                            # via its committed tactics. Human review still checks semantics.
                            attempt_root = work/'attempt'
                            if attempt_root.exists():
                                shutil.rmtree(attempt_root)
                            path = attempt_root/(p['module'].replace('.', '/')+'.lean')
                            path.parent.mkdir(parents=True)
                            audit = c['source'] + '\n' + '\n'.join('#print axioms '+t for t in p['theorems'])+'\n'
                            path.write_text(audit, encoding='utf-8')
                            (ad/'audited.lean').write_text(audit, encoding='utf-8')
                            olean = path.with_suffix('.olean')
                            log = ad/'lean.log'
                            record = execute(['lake','env','lean','--root='+str(attempt_root),
                                              '-DwarningAsError=true','-j','2','-o',str(olean),str(path)],
                                             log, min(p['timeout_seconds'], max(0,deadline-time.monotonic())),
                                             root, env)
                            record.update(candidate=cid, source_sha256=c['sha256'], log_sha256=digest(log))
                            if record['returncode'] == 0:
                                try:
                                    record['axioms'] = parse_audit(log.read_text(encoding='utf-8',errors='replace'),p['theorems'])
                                    dest = accepted/(p['module'].replace('.', '/')+'.olean')
                                    dest.parent.mkdir(parents=True, exist_ok=True)
                                    # Lean 4.36 can emit split olean artifacts; retain all companions.
                                    for item in path.parent.glob(path.stem+'.olean*'):
                                        shutil.copy2(item, dest.parent/item.name)
                                    if not dest.is_file():
                                        raise ValueError('missing compiled module')
                                    result.update(status='proved', context=plan['context'], candidate=cid,
                                                  source_sha256=c['sha256'], log_sha256=record['log_sha256'],
                                                  axioms=record['axioms'])
                                    shutil.copy2(src,directory/'solution.lean')
                                except ValueError as exc:
                                    record['audit_error'] = str(exc)
                            result['attempts'].append(record)
                            write(ad/'attempt.json',record)
                            write(out/'summary.json',summary)
                            if result['status'] == 'proved':
                                break
                            if time.monotonic() >= deadline:
                                result['status']='budget_exhausted'
                                break
                write(directory/'result.json',result)
                write(out/'summary.json',summary)
    except Exception as exc:
        summary['runner_error'] = repr(exc)
    summary['counts'] = dict(Counter(x['status'] for x in summary['results'].values()))
    summary['status'] = 'complete' if all(x['status']=='proved' for x in summary['results'].values()) and 'runner_error' not in summary else 'incomplete'
    write(out/'summary.json',summary)
    if summary['status']=='complete':
        write(out/'completed.json',{'plan_id':plan['plan_id'],'summary_sha256':digest(out/'summary.json')})
    return summary['status']=='complete'


def collect(plan, artifacts, out, root=ROOT):
    verify_plan(plan, root)
    _, problems, order = load_bank(plan['manifest'], root)
    out.mkdir(parents=True, exist_ok=True)
    if (out/'combined-summary.json').exists() or (out/'completed.json').exists():
        raise ValueError('refusing to overwrite combined evidence')
    proved = dict(plan['prior'])
    results = {}
    shard_errors = {}
    for s in plan['shards']:
        idx = s['id']
        directory = artifacts/f'shard-{idx}'
        try:
            summary = read(directory/'summary.json')
            if (summary['plan_id'] != plan['plan_id'] or summary['context'] != plan['context'] or
                summary['commit'] != plan['commit'] or summary['shard'] != idx or
                set(summary['results']) != set(s['problems'])):
                raise ValueError('summary does not match planned shard')
            marker = directory/'completed.json'
            if marker.exists() and read(marker) != {'plan_id':plan['plan_id'],'summary_sha256':digest(directory/'summary.json')}:
                raise ValueError('invalid completion marker')
            expected = {'lean_revision': LEAN_REV, 'packages': {p['name']:p['rev'] for p in read(root/'lake-manifest.json')['packages']}}
            if read(directory/'toolchain.json') != expected:
                raise ValueError('toolchain evidence mismatch')
            if not marker.exists() or summary.get('status') != 'complete' or 'runner_error' in summary:
                shard_errors[str(idx)] = summary.get('runner_error', 'shard incomplete')
            for pid in s['problems']:
                p, rec = problems[pid], summary['results'][pid]
                result = dict(rec)
                if rec['status']=='proved':
                    try:
                        if not proof_matches(p,rec,plan['context']):
                            raise ValueError('proof identity mismatch')
                        pd = directory/'problems'/pid
                        ad = pd/rec['candidate']
                        log = ad/'lean.log'
                        attempt = read(ad/'attempt.json')
                        if (attempt['returncode'] != 0 or attempt['timeout'] or
                            attempt['candidate'] != rec['candidate'] or
                            attempt['source_sha256'] != rec['source_sha256'] or
                            attempt['log_sha256'] != rec['log_sha256'] or
                            attempt.get('axioms') != rec['axioms'] or
                            (ad/'audited.lean').read_text(encoding='utf-8') !=
                                p['rendered'][rec['candidate']]['source'] + '\n' + '\n'.join('#print axioms '+t for t in p['theorems'])+'\n' or
                            digest(ad/'candidate.lean') != rec['source_sha256'] or
                            digest(pd/'solution.lean') != rec['source_sha256'] or
                            digest(log) != rec['log_sha256'] or
                            parse_audit(log.read_text(encoding='utf-8',errors='replace'),p['theorems']) != rec['axioms'] or
                            any(results.get(d,{}).get('status')!='proved' for d in p['depends_on'])):
                            raise ValueError('invalid accepted proof evidence or dependency')
                    except (OSError,ValueError,KeyError,TypeError) as exc:
                        result = {'status':'invalid_evidence','error':str(exc)}
                results[pid] = result
        except (OSError,ValueError,KeyError,TypeError) as exc:
            shard_errors[str(idx)] = str(exc)
            for pid in s['problems']:
                results[pid] = {'status':'missing_or_invalid_shard','error':str(exc)}
    for pid in plan['selected']:
        proved.pop(pid,None)
        if results[pid]['status']=='proved':
            rec=results[pid]
            proved[pid]={k:rec[k] for k in ('status','context','fingerprint','candidate','source_sha256','log_sha256','axioms')}
            proved[pid]['origin']={'plan_id':plan['plan_id'],'commit':plan['commit']}
    for pid in order:
        if pid in proved and any(d not in proved for d in problems[pid]['depends_on']):
            proved.pop(pid)
    next_ids = [p for p in order if p not in proved]
    complete = not shard_errors and all(results[p]['status']=='proved' for p in plan['selected'])
    combined = {'schema_version':1,'plan_id':plan['plan_id'],'commit':plan['commit'],'context':plan['context'],
                'status':'complete' if complete else 'incomplete','counts':dict(Counter(r['status'] for r in results.values())),
                'shard_errors':shard_errors,'results':results,'retained_proved':len(proved),
                'next_unresolved':next_ids,'certification':'exploratory_only'}
    write(out/'combined-summary.json',combined)
    write(out/'next-progress.json',{'schema_version':1,'proved':proved})
    write(out/'next-selection.json',{'unresolved':next_ids,'retained':list(proved)})
    write(out/'plan.json',plan)
    if complete:
        write(out/'completed.json',{'plan_id':plan['plan_id'],'summary_sha256':digest(out/'combined-summary.json')})
    return combined


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    subs=parser.add_subparsers(dest='command',required=True)
    p=subs.add_parser('plan'); p.add_argument('--manifest',default=DEFAULT_BANK); p.add_argument('--progress',default=DEFAULT_PROGRESS)
    p.add_argument('--only',default=''); p.add_argument('--shards',type=int,default=16); p.add_argument('--force',action='store_true'); p.add_argument('--out',type=Path,required=True)
    p=subs.add_parser('run'); p.add_argument('--plan',type=Path,required=True); p.add_argument('--shard',type=int,required=True); p.add_argument('--out',type=Path,required=True); p.add_argument('--budget-seconds',type=int,default=10800)
    p=subs.add_parser('collect'); p.add_argument('--plan',type=Path,required=True); p.add_argument('--artifacts',type=Path,required=True); p.add_argument('--out',type=Path,required=True)
    a=parser.parse_args()
    if a.command=='plan':
        plan=make_plan(a.manifest,a.progress,a.only,a.shards,a.force); write(a.out,plan)
        print(json.dumps({'plan_id':plan['plan_id'],'selected':len(plan['selected']),'skipped':len(plan['skipped']),'shards':plan['shards']}))
        return 0
    if a.command=='run':
        return 0 if run_shard(read(a.plan),a.shard,a.out,a.budget_seconds) else 1
    result=collect(read(a.plan),a.artifacts,a.out)
    print(json.dumps({k:result[k] for k in ('status','counts','retained_proved','next_unresolved')}))
    return 0 if result['status']=='complete' else 1


if __name__=='__main__':
    raise SystemExit(main())

#!/usr/bin/env python3
"""Check source inventory, build Lean, and audit the registered theorem axioms."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / 'verification/proofs.json'
LEVELS = ROOT / 'verification/levels.json'
SMOKE = ROOT / 'tests/PrecisionSmoke.lean'
LOCAL = ROOT / 'verification/local'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory() -> list[dict[str, str]]:
    entries = []
    modules = sorted((ROOT / 'AxiomInfer').rglob('*.lean'))
    if not modules:
        raise ValueError('No Lean modules found')
    expected_imports = {'import ' + '.'.join(p.relative_to(ROOT).with_suffix('').parts) for p in modules}
    imports = set((ROOT / 'AxiomInfer.lean').read_text(encoding='utf-8').splitlines())
    if imports != expected_imports:
        raise ValueError('Root library imports do not match modules')
    for path in modules:
        text = path.read_text(encoding='utf-8')
        # The bootstrap uses one namespace and plain top-level theorem declarations.
        # If we expand that convention, expand inventory extraction deliberately.
        namespaces = re.findall(r'^namespace ([\w.]+)$', text, re.M)
        if len(namespaces) != 1:
            raise ValueError(f'Unsupported namespace layout: {path}')
        code = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
        code = re.sub(r'--[^\n]*', '', code)
        if re.search(r'^\s*(?:axiom|constant|opaque)\s+\w', code, re.M):
            raise ValueError(f'Unreviewed opaque or axiomatic declaration: {path}')
        for name in re.findall(r'^theorem (\w+)', text, re.M):
            entries.append({'theorem': namespaces[0]+'.'+name,
                            'source': path.relative_to(ROOT).as_posix(),
                            'source_sha256': digest(path),
                            'status':'authored_unchecked'})
    return entries


def run(*command: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, cwd=ROOT, text=True, encoding='utf-8',
                          errors='replace', stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inventory-only', action='store_true', help='Static inventory only; never certifies proofs.')
    parser.add_argument('--refresh-registry', action='store_true', help='Refresh authored, unchecked source inventory.')
    args = parser.parse_args()
    current = inventory()
    if args.refresh_registry:
        REGISTRY.write_text(json.dumps({'schema_version':1,'theorems':current},indent=2)+'\n', encoding='utf-8')
    if json.loads(REGISTRY.read_text(encoding='utf-8'))['theorems'] != current:
        raise ValueError('Theorem inventory or source hash differs; review changes and refresh the registry.')
    names = [e['theorem'] for e in current]
    if len(set(names)) != len(names):
        raise ValueError('Duplicate theorem names')
    levels = json.loads(LEVELS.read_text(encoding='utf-8'))
    components = levels['components']
    ids = [row['id'] for row in components]
    if len(set(ids)) != len(ids):
        raise ValueError('Duplicate scoped component ID')
    if levels['native_l4']:
        raise ValueError('Native L4 claims require a separately implemented native refinement audit')
    for row in components:
        if row['level'] not in {'L0','L1','L2','L3'} or not row['scope'] or not row['limits']:
            raise ValueError(f'Invalid scoped level entry: {row}')
        required = set(row['required_theorems'])
        if not required or not required.issubset(names):
            raise ValueError(f'Unknown or missing scoped theorem requirements: {row["id"]}')
    print(f'Static inventory: {len(names)} theorem scripts; no kernel status implied.')
    if args.inventory_only:
        return 0
    LOCAL.mkdir(parents=True, exist_ok=True)
    # Never leave a successful stale report after a new failed invocation.
    report_path = LOCAL / 'audit.json'
    report = {'status':'failed_or_incomplete', 'theorem_count':len(names),
              'commit':run('git','rev-parse','HEAD').stdout.strip(),
              'tracked_changes':run('git','status','--porcelain','--untracked-files=no').stdout.splitlines(),
              'toolchain':(ROOT/'lean-toolchain').read_text(encoding='utf-8').strip(),
              'input_sha256':{p.relative_to(ROOT).as_posix():digest(p) for p in
                              [ROOT/'lean-toolchain', ROOT/'lakefile.lean', ROOT/'lake-manifest.json',
                               ROOT/'tools/audit_proofs.py', ROOT/'AxiomInfer.lean', REGISTRY,
                               ROOT/'verification/obligations.json', LEVELS, SMOKE, *sorted((ROOT/'AxiomInfer').rglob('*.lean'))]},
              'allowed_axioms':sorted(ALLOWED), 'theorems':[]}
    report_path.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    try:
        version=run('lake','env','lean','--version')
        report['lean_version']=version.stdout.strip()
        if version.returncode:
            raise RuntimeError(version.stdout)
        build=run('lake','build')
        (LOCAL/'build.log').write_text(build.stdout,encoding='utf-8')
        print(build.stdout)
        if build.returncode or re.search(r'uses [\'`]?sorry|sorryAx', build.stdout):
            raise RuntimeError('Lean build failed or contained an incomplete declaration')
        audit_file=LOCAL/'Audit.lean'
        audit_file.write_text('import AxiomInfer\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n',encoding='utf-8')
        audited=run('lake','env','lean',str(audit_file))
        (LOCAL/'axioms.log').write_text(audited.stdout,encoding='utf-8')
        if audited.returncode:
            print(audited.stdout)
            raise RuntimeError('Lean axiom audit failed')
        found={}
        pattern=r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        for match in re.finditer(pattern,audited.stdout):
            found[match.group(1)]={x.strip() for x in (match.group(2) or '').split(',') if x.strip()}
        for name in names:
            if name not in found:
                raise RuntimeError(f'Missing audit output for {name}')
            unexpected=found[name]-ALLOWED
            report['theorems'].append({'theorem':name,'axioms':sorted(found[name]),'unexpected_axioms':sorted(unexpected)})
            if unexpected:
                raise RuntimeError(f'Unexpected axioms for {name}: {unexpected}')
        smoke = run('lake','env','lean',str(SMOKE))
        (LOCAL/'precision-smoke.log').write_text(smoke.stdout,encoding='utf-8')
        if smoke.returncode:
            raise RuntimeError(f'Lean executable regression checks failed: {smoke.stdout}')
        report['lean_executable_guards'] = len(re.findall(r'^#guard ', SMOKE.read_text(encoding='utf-8'), re.M))
        # Check no source changed while the audit ran.
        for path, expected in report['input_sha256'].items():
            if digest(ROOT/path)!=expected:
                raise RuntimeError(f'Source changed during audit: {path}')
        report['reviewed_scoped_levels'] = components
        report['native_l4'] = []
        report['status']='lean_checked_allowed_axioms_only'
        print(f'Checked {len(names)} theorem declarations; all axioms within allowlist.')
        return 0
    except (OSError, RuntimeError) as exc:
        report['error']=str(exc)
        print(f'Audit incomplete: {exc}',file=sys.stderr)
        return 1
    finally:
        report_path.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')


if __name__=='__main__':
    raise SystemExit(main())

#!/usr/bin/env python3
"""Verify the combined published replacement, then prune its exact intermediate artifacts.

Only the collector needs actions:write. No proof success criterion is used for
pruning; complete, intact evidence (including failed proof attempts) is required.
Never prune another attempt or the combined replacement. Preflight
ALL candidate IDs and their contents before the first destructive API call.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import shutil
import tempfile

from tools import verify_proof_artifact as va
from tools import proof_artifact_names as names


def list_artifacts(repo, run_id):
    command = ['gh', 'api', '--method', 'GET', '--paginate', '--slurp',
               f'repos/{repo}/actions/runs/{run_id}/artifacts?per_page=100']
    response = subprocess.run(command, check=True, stdout=subprocess.PIPE, timeout=60)
    pages = json.loads(response.stdout)
    if not isinstance(pages, list) or not all(isinstance(p.get('artifacts'), list) for p in pages):
        raise ValueError('Malformed run artifact listing')
    return [row for page in pages for row in page['artifacts']]


def delete_artifact(repo, artifact_id):
    # Do not retry destructive operations blindly: the first request may have
    # succeeded remotely despite a lost response. Preserve the receipt.
    subprocess.run(['gh', 'api', '--method', 'DELETE',
                    f'repos/{repo}/actions/artifacts/{artifact_id}'], check=True, timeout=30)


def write_receipt(path, receipt):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    temp.replace(path)


def check_identity(row, artifact_id, name, run_id, commit):
    workflow = row.get('workflow_run') or {}
    if (row.get('id') != artifact_id or row.get('name') != name or
            row.get('expired') is not False or workflow.get('id') != run_id or
            (workflow.get('head_sha') is not None and workflow['head_sha'] != commit)):
        raise ValueError('Intermediate artifact identity mismatch: ' + name)


def preflight(repo, run_id, combined_id, prefix, directory, plan, expected):
    wanted = {f'{prefix}-s{i}': i for i in expected}
    # The plan artifact is an exact two-file projection of the combined
    # tree. Reject any extra or mismatching member before deleting anything.
    wanted[f'{prefix}-plan'] = None
    rows = va.retry_read(lambda: list_artifacts(repo, run_id), 'Run artifact listing')
    by_name = {}
    for row in rows:
        name = row.get('name')
        if name not in wanted:
            continue
        if name in by_name:
            raise ValueError('Ambiguous intermediate artifact name: ' + name)
        by_name[name] = row
    if set(by_name) != set(wanted):
        raise ValueError('Run artifact listing is missing expected intermediate artifact IDs')
    candidates = []
    seen = {combined_id}
    with tempfile.TemporaryDirectory(prefix='infer-prune-') as tmp:
        archive = Path(tmp)/'artifact.zip'
        plan_projection = Path(tmp)/'plan'
        plan_projection.mkdir()
        for member in ('plan.json', 'l4-coverage-summary.json'):
            source = directory/member
            if not source.is_file() or source.is_symlink():
                raise ValueError('Missing or invalid combined plan member: ' + member)
            shutil.copyfile(source, plan_projection/member)
        # Put the plan last so a failed shard deletion leaves it available.
        for name, idx in sorted(wanted.items(), key=lambda item: (item[1] is None, item[1] or 0)):
            label = 'Plan' if idx is None else f'Shard {idx}'
            listed = by_name[name]
            aid = listed.get('id')
            if type(aid) is not int or aid <= 0 or aid in seen:
                raise ValueError('Invalid or duplicate intermediate artifact ID')
            seen.add(aid)
            check_identity(listed, aid, name, run_id, plan['commit'])
            remote = va.retry_read(lambda: va.gh_metadata(repo, aid), f'{label} metadata')
            check_identity(remote, aid, name, run_id, plan['commit'])
            if any(listed.get(key) != remote.get(key) for key in ('size_in_bytes', 'digest')):
                raise ValueError('Intermediate artifact metadata changed: ' + name)
            va.retry_read(lambda: va.gh_download(repo, aid, archive), f'{label} ZIP download')
            digest = va.file_sha256(archive)
            if (archive.stat().st_size != remote['size_in_bytes'] or
                    (remote.get('digest') and remote['digest'].lower() != 'sha256:' + digest)):
                raise ValueError('Intermediate ZIP size or SHA-256 mismatch: ' + name)
            # The combined ZIP was checked byte-for-byte against the local tree.
            # Verify the exact remote shard ID matches that tree before deletion.
            projection = plan_projection if idx is None else directory/'shards'/f'shard-{idx}'
            count = va.verify_contents(archive, projection, required_files=())
            candidates.append({'artifact_id': aid, 'name': name, 'shard': idx,
                               'kind': 'plan' if idx is None else 'shard',
                               'sha256': digest, 'files': count})
    return candidates


def finalize(repo, run_id, attempt, artifact_id, upload_digest, directory, prefix,
             *, cleanup_shards, ledger):
    receipt = {'schema_version': 1, 'repository': repo, 'run_id': run_id,
               'run_attempt': attempt, 'combined_artifact_id': artifact_id,
               'status': 'verification_pending', 'verified_shards': [], 'verified_plan': None, 'deleted': []}
    write_receipt(ledger, receipt)
    try:
        receipt['combined'] = va.verify_published(repo, run_id, attempt, artifact_id,
                                                  upload_digest, directory, prefix)
        receipt['status'] = 'verified'
        write_receipt(ledger, receipt)
        if not cleanup_shards:
            receipt.update(status='kept', reason='cleanup_disabled')
            return receipt
        plan = json.loads((directory/'plan.json').read_text(encoding='utf-8'))
        collection = json.loads((directory/'collection.json').read_text(encoding='utf-8'))
        expected = [s['id'] for s in plan['shards']]
        if (len(expected) != len(set(expected)) or collection['expected_shards'] != expected or
                collection['plan_id'] != plan['plan_id'] or collection['commit'] != plan['commit']):
            raise ValueError('Collection does not match the verified plan')
        if (collection['collection_status'] != 'complete' or
                collection['all_shards_collected'] is not True or
                sorted(collection['collected_shards']) != sorted(expected) or
                any(collection[k] for k in ('missing_shards', 'unusable_shards', 'invalid_shards'))):
            receipt.update(status='kept', reason='incomplete_or_invalid_collection')
            return receipt
        # All intermediates must pass preflight before deleting any, including
        # the plan of a complete zero-work run.
        prefix = names.require_checkout_prefix(prefix, run_id, attempt)
        candidates = preflight(repo, run_id, artifact_id, prefix, directory, plan, expected)
        receipt['verified_shards'] = [row for row in candidates if row['kind'] == 'shard']
        receipt['verified_plan'] = next(row for row in candidates if row['kind'] == 'plan')
        receipt['status'] = 'preflight_complete'
        write_receipt(ledger, receipt)
        for row in candidates:
            receipt['deleting'] = row['artifact_id']
            write_receipt(ledger, receipt)
            delete_artifact(repo, row['artifact_id'])
            receipt['deleted'].append(row['artifact_id'])
            receipt.pop('deleting')
            write_receipt(ledger, receipt)
        receipt['status'] = 'deleted'
        return receipt
    except Exception as exc:
        receipt.update(status='failed', error=str(exc))
        raise
    finally:
        write_receipt(ledger, receipt)
        print(json.dumps(receipt, indent=2), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True)
    parser.add_argument('--run-id', type=int, required=True)
    parser.add_argument('--attempt', type=int, required=True)
    parser.add_argument('--artifact-id', type=int, required=True)
    parser.add_argument('--upload-digest', required=True)
    parser.add_argument('--directory', type=Path, required=True)
    parser.add_argument('--artifact-prefix', required=True)
    parser.add_argument('--ledger', type=Path, required=True)
    parser.add_argument('--delete-shards', action='store_true')
    args = parser.parse_args()
    finalize(args.repo, args.run_id, args.attempt, args.artifact_id, args.upload_digest,
             args.directory, args.artifact_prefix, cleanup_shards=args.delete_shards, ledger=args.ledger)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Verify the published Actions proof bundle, tolerating delayed API visibility."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile
import time
import zipfile

# Same bounded schedule used in AxiomAD. A successful upload is not a
# guarantee that the REST metadata and download endpoints are already ready.
PUBLISHED_READ_BACKOFF = (1, 2, 4, 8, 16, 30, 30)


def retry_read(operation, description):
    for delay in (*PUBLISHED_READ_BACKOFF, None):
        try:
            return operation()
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
            if delay is None:
                raise
            print(f'{description} failed ({exc}); retrying in {delay}s', flush=True)
            time.sleep(delay)


def gh_metadata(repo, artifact_id):
    result = subprocess.run(['gh', 'api', '--method', 'GET',
                             f'repos/{repo}/actions/artifacts/{artifact_id}'],
                            check=True, stdout=subprocess.PIPE, timeout=20)
    return json.loads(result.stdout)


def gh_download(repo, artifact_id, path):
    # Failed or timed out transfers can leave partial files. Each retry starts
    # with a fresh file; verification never sees a failed transfer as success.
    path.unlink(missing_ok=True)
    with path.open('wb') as stream:
        subprocess.run(['gh', 'api', '--method', 'GET',
                        f'repos/{repo}/actions/artifacts/{artifact_id}/zip'],
                       check=True, stdout=stream, timeout=90)


def stream_sha256(stream):
    return hashlib.file_digest(stream, 'sha256').hexdigest()


def file_sha256(path):
    with path.open('rb') as stream:
        return stream_sha256(stream)


def verify_contents(path, directory, *, required_files=None):
    if required_files is None:
        required_files = {'combined-summary.json', 'plan.json', 'next-progress.json', 'next-selection.json'}
    expected = {}
    for file in directory.rglob('*'):
        if file.is_symlink():
            raise ValueError(f'Unexpected symlink in local evidence: {file}')
        if file.is_file():
            relative = file.relative_to(directory)
            if any(part.startswith('.') for part in relative.parts):
                raise ValueError(f'Hidden evidence would be excluded by upload: {relative}')
            expected[relative.as_posix()] = file
    if not expected or not set(required_files).issubset(expected):
        raise ValueError('Local evidence is incomplete')
    with zipfile.ZipFile(path) as archive:
        actual = {}
        for member in archive.infolist():
            if member.is_dir():
                continue
            name = member.filename
            rel = PurePosixPath(name)
            if rel.is_absolute() or '..' in rel.parts or name != rel.as_posix() or name in actual:
                raise ValueError(f'Invalid or duplicate ZIP path: {name}')
            actual[name] = member
        if set(actual) != set(expected):
            raise ValueError('Published ZIP file list differs from local evidence')
        for name, file in expected.items():
            if actual[name].file_size != file.stat().st_size:
                raise ValueError(f'Published file size mismatch: {name}')
            with archive.open(actual[name]) as stream:
                if stream_sha256(stream) != file_sha256(file):
                    raise ValueError(f'Published file hash mismatch: {name}')
    return len(expected)


def verify_published(repo, run_id, attempt, artifact_id, upload_digest, directory, artifact_prefix=None):
    if not re.fullmatch(r'[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', repo):
        raise ValueError('Invalid repository')
    if min(run_id, attempt, artifact_id) <= 0:
        raise ValueError('Invalid artifact identity')
    digest = upload_digest.removeprefix('sha256:').lower()
    if not re.fullmatch(r'[0-9a-f]{64}', digest):
        raise ValueError('Missing or invalid upload digest')
    if artifact_prefix is None:
        name = f'axiominfer-proof-batch-{run_id}-{attempt}-combined'
    else:
        # Import via module path also when invoked directly as a script.
        try:
            from .proof_artifact_names import require_checkout_prefix
        except ImportError:
            from proof_artifact_names import require_checkout_prefix
        name = require_checkout_prefix(artifact_prefix, run_id, attempt) + '-combined'
        plan = json.loads((directory / 'plan.json').read_text(encoding='utf-8'))
        commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=Path(__file__).resolve().parents[1], text=True).strip()
        if plan.get('commit') != commit:
            raise ValueError('Published plan commit differs from checkout')
    metadata = retry_read(lambda: gh_metadata(repo, artifact_id), 'Published artifact metadata')
    if (metadata['id'] != artifact_id or metadata['name'] != name or metadata['expired']
            or (metadata.get('workflow_run') or {}).get('id') != run_id):
        raise ValueError('Published artifact identity mismatch')
    remote_digest = metadata.get('digest')
    if remote_digest and remote_digest.lower() != 'sha256:' + digest:
        raise ValueError('Published artifact metadata digest mismatch')
    with tempfile.TemporaryDirectory(prefix='axiominfer-published-') as tmp:
        path = Path(tmp)/'published.zip'
        retry_read(lambda: gh_download(repo, artifact_id, path), 'Published artifact ZIP download')
        if path.stat().st_size != metadata['size_in_bytes'] or file_sha256(path) != digest:
            raise ValueError('Published ZIP size or SHA-256 mismatch')
        count = verify_contents(path, directory)
    # Identity/content mismatches are never retried. No artifacts are deleted.
    return {'status': 'verified', 'artifact_id': artifact_id, 'run_id': run_id,
            'run_attempt': attempt, 'name': name, 'sha256': digest, 'files': count}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True)
    parser.add_argument('--run-id', type=int, required=True)
    parser.add_argument('--attempt', type=int, required=True)
    parser.add_argument('--artifact-id', type=int, required=True)
    parser.add_argument('--upload-digest', required=True)
    parser.add_argument('--directory', type=Path, required=True)
    parser.add_argument('--artifact-prefix')
    args = parser.parse_args()
    print(json.dumps(verify_published(args.repo, args.run_id, args.attempt, args.artifact_id,
                                     args.upload_digest, args.directory, args.artifact_prefix)), flush=True)


if __name__ == '__main__':
    main()

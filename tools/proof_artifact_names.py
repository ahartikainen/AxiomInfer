#!/usr/bin/env python3
"""AxiomAD-compatible readable proof artifact names bound to Git/run identity."""
from __future__ import annotations

import argparse
import re
import subprocess
import unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'AxiomInfer-proof-batch-'


def artifact_label(subject, commit):
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise ValueError('artifact label requires the full checked-out Git SHA')
    ascii_subject = unicodedata.normalize('NFKD', subject).encode('ascii', 'ignore').decode('ascii')
    slug = re.sub(r'[^a-z0-9]+', '-', ascii_subject.lower()).strip('-')[:64].rstrip('-')
    return f'{PREFIX}{slug or "commit"}--{commit[:12]}'


def artifact_prefix(subject, commit, run, attempt):
    if min(run, attempt) <= 0:
        raise ValueError('invalid artifact run or attempt')
    return f'{artifact_label(subject, commit)}--{run}-{attempt}'


def checkout_prefix(run, attempt, root=ROOT):
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip()
    subject = subprocess.check_output(['git', 'show', '-s', '--format=%s', 'HEAD'], cwd=root,
                                      encoding='utf-8', errors='replace').strip()
    return artifact_prefix(subject, commit, run, attempt)


def require_checkout_prefix(prefix, run, attempt, root=ROOT):
    expected = checkout_prefix(run, attempt, root)
    if prefix != expected:
        raise ValueError('artifact prefix differs from checked-out commit/run/attempt')
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run-id', type=int, required=True)
    parser.add_argument('--attempt', type=int, required=True)
    args = parser.parse_args()
    print(checkout_prefix(args.run_id, args.attempt))


if __name__ == '__main__':
    main()

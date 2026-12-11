#!/usr/bin/env python3
"""Assemble additive banks without invalidating the existing proof context."""
from __future__ import annotations
import argparse
from pathlib import Path
from . import proof_batch as pb

ROOT = pb.ROOT
DIRECTORY = Path('research/proof-batches')
INDEX = DIRECTORY / 'index.json'
MASTER = DIRECTORY / 'bank.json'
CURRENT = DIRECTORY / 'current.txt'


def assemble(root=ROOT):
    index = pb.read(root / INDEX)
    if index.get('schema_version') != 1 or not index.get('banks'):
        raise ValueError('invalid proof bank index')
    seen_banks, seen_ids = set(), set()
    problems = []
    for relative in index['banks']:
        if relative in seen_banks:
            raise ValueError('duplicate bank path')
        path = pb.inside(root, relative)
        if not path.is_relative_to((root / DIRECTORY).resolve()):
            raise ValueError('bank path outside proof bank directory')
        bank = pb.read(path)
        if bank.get('schema_version') != 1:
            raise ValueError('invalid bank schema')
        seen_banks.add(relative)
        for p in bank['problems']:
            if p['id'] in seen_ids:
                raise ValueError('duplicate problem across banks: ' + p['id'])
            seen_ids.add(p['id'])
            problems.append(p)
    return {'schema_version': 1, 'batch_id': 'axiominfer-l4-program',
            'description': 'Cumulative exploratory proof bank; evidence tracked by stable problem fingerprints.',
            'problems': problems}


def check(root=ROOT):
    expected = assemble(root)
    if pb.read(root / MASTER) != expected:
        raise ValueError('merged bank is stale; run python -m tools.proof_bank build')
    # The current retry descriptor is validated separately by proof_batch_resume.
    # Building a new bank must be possible before preparing its next retry.
    bank, problems, order = pb.load_bank(MASTER.as_posix(), root)
    return bank, problems, order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['build', 'check'])
    args = parser.parse_args()
    if args.command == 'build':
        pb.write(ROOT / MASTER, assemble())
    bank, _, order = check()
    print(f'{bank["batch_id"]}: {len(order)} unique proof targets')


if __name__ == '__main__':
    main()

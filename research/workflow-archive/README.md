# Retired manual workflow entry points

Round 77 moves the eight superseded provider workflow definitions out of
`.github/workflows/` to keep the launch menu small. These files are historical
references, not active GitHub Actions workflows. The verification scripts,
registries, proofs, and retained evidence remain in place. The active development
audit rebuilds and checks the full dependency chain, including the stages that
used to have separate workflow entry points.

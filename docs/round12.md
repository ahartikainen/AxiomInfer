# Round 12 — Prove dense SoftAbs Frechet derivative and spectral certificates

## Scope

General symmetric-matrix Frechet differentiability of the SoftAbs functional calculus, including repeated eigenvalues and crossings; exact rational spectral witness checker, interval spectral derivative, scalar divided-difference bound and matrix backward-error bound. Existing dense inverse, solve and log determinant retained.

## Limits

Exact orthogonal witness/eigenvalue and derivative intervals supplied; exact rational witness validation and conservative backward error are not a general approximate eigensolver. Coarse derivative interval need not be tight. Hessian and higher derivative oracle discharge remains.

No Rust code or native L4 claim. Use `python tools/audit_proofs.py` for full CI audit. The accompanying scoped validation evidence records freshly compiled modules, new theorem axiom dependencies and new guards; unchanged baseline source retains its previous evidence.

The mixed-basis proof compares exact spectral witnesses for both matrices and bounds the remainder after subtracting the candidate differential. It does not differentiate eigenvectors. The Frechet derivative is proved on the real symmetric subspace. The elementwise max-norm metric backward-error bound uses a conservative dimension factor d^4.

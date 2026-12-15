# Verification atlas maintenance

The top-level README embeds a generated, script-free SVG. Its linked standalone
[HTML dashboard](../../docs/verification-progress.html) works offline, with the
same palette, dot/list views, filtering, grouped inventories and detail panel
as the AxiomAD atlas. No third-party browser libraries are required.

## Update after a proof round

```sh
python scripts/update_verification_progress.py
python scripts/update_verification_progress.py --check
```

This reads the actual level, coverage, obligation, native worklist, acceptance,
core theorem, proof-bank and provider registries, along with the current hosted
suite plans. Round 95 review links supplement (but do not override) those live
registries. All 63 currently registered scopes and all six gates for each are
included; a disappearing historical scope/gate requires a reviewed migration.
New registry items and new hosted cases are rendered without inventing levels.
The generation is deterministic and `--check` detects stale generated outputs.
The existing Python regression suite checks that the committed atlas is current.

After a successful main-branch development audit (requires `gh` authentication
and the audited commit locally):

```sh
python scripts/update_verification_progress.py --record-run RUN_ID
python scripts/update_verification_progress.py --check
```

The recorder reads the successful workflow run, selects its exact combined
artifact, verifies the GitHub SHA-256, all file hashes, the run/commit identity,
the matching audited source inputs, and the complete guard and theorem lists.
It reuses the repository's existing receipt validators for the original Lean
logs, provider and native regression reports. For incremental evidence it checks
the reuse sidecar and relies on the successful hosted collector for cross-run
ancestry/remote provenance; it does not invent a fresh proof execution. Original
execution identities remain intact. Failed/partial runs are not recorded as
passes. The recorder never writes to GitHub or changes certification registries.

The atlas stores a conservative full-plan hash, independent of Python's version-
specific AST serialization. The hosted reuse fingerprint remains separate. If
shared runner files change, even to add another suite, the atlas may show earlier
passes as historical until a new successful incremental audit is recorded. That
is a presentation-level invalidation, not a change to the actual hosted reuse
policy. Last reviewed audit totals remain visible separately from current
matching-plan totals. The next hosted run can still skip the unchanged suites. Record the
successful run before committing its ledger and generated views together.

The initial evidence is development audit [49469826423](https://github.com/ahartikainen/AxiomInfer/actions/runs/49469826423),
commit `00433306cce9c04aed89f4bc47dbf522ee2e5cad`, artifact `16846544701`.
The locally reconstructed baseline tree matches GitHub's exact tree hash
`a4fc4337ae26fc2096a9919ccb46d2f0bf8f4499`. Its 516 inventoried evidence files,
13 suite receipts, 4,290 guards and 457 theorem audits were checked for this
snapshot. This is not a new independent Lean execution. Core and historical
provider inventories retain their separate evidence status.

## What the dots mean

- Maturity: the registered L0–L3 scope and its stated limits. Blue L3 does not
  certify the entire algorithm. Green L4 is reserved for a native certification
  accepted by the registry and its verifier. L5/L6 colors are reserved to align
  visually with AxiomAD; they are not currently defined AxiomInfer claims.
- Closure gates, obligations, acceptance cases, native candidates and theorem
  targets: grey unless the exact item has a registered maturity level. Outlines
  distinguish supporting/historical or matching hosted evidence; they do not mean
  gate closure. The MIR matches are not verified extraction.
- Hosted suites, guard IDs and axiom-query names: the original pass is recorded
  when the current complete plan hash matches. Changed plans remain historical
  until reviewed again. No proof count is an L4 level.
- Core theorem, integrated bank, earlier reference campaign, provider and AD
  inventories: show all current registered entries and their own evidence.
  The lists overlap and must not be added as a completion percentage.

The repository currently rejects all native L4 registrations because its full
native refinement verifier is not implemented. The atlas also fails closed if
that schema changes. When the genuine native verifier and registration schema
are introduced, update the generator's maturity/gate validation in the same
reviewed patch so green dots reflect actual accepted certificates. Never edit
maturity levels in the generated image or HTML. The dashboard does not confer
certification, promise coverage of unregistered APIs, or replace existing audits.

GitHub renders the README SVG directly; download the HTML to use its interactive
features (GitHub's file viewer does not run arbitrary JavaScript). The view can
also be served by an existing static documentation site without modifications.

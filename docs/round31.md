# Round 31: Constructed guarded RMHMC branches and refinement progress

Lean-only reference development; no native implementation and no change to the
52-scope verification-level inventory. Base: `45a9ca770d6a3975a9009884bb26b3bc2ceb5cbe`.

## Checked scope

- `BranchConstruction`: strict image and contraction certificates establish existence,
  uniqueness and interior membership of both implicit roots. The actual kick and drift
  derivatives are connected to the certified contraction. `toStableBranch` derives the
  branch from the uniform certificates. `phaseDomain` is a measurable rectangular set;
  its classifier distinguishes proven inclusion, proven exclusion and unresolved overlap.
- `UniformBranchSearch`: a bounded, executable initialization search validates entire
  phase/root boxes using force, velocity and derivative enclosures. Its soundness
  constructs the same fixed mathematical branch. The candidate must be fixed before
  a Markov run; this is not a state-dependent root-policy selection theorem.
- `BranchResolution`: tightening endpoint sequences eventually certify strict domain
  inclusion, exclusion, separation of unequal points and strict reverse-domain inclusion.
  The finite first-success search is sound for a common reference and eventually has a
  successful finite prefix if the underlying evaluation eventually succeeds.
- `ResidualRefinement`: rational midpoint Picard steps projected onto the same root
  region have a nonexpansive projection bound and, for a successful sequence with
  certified point evaluation error at most e and contraction factor c < 1, error at
  most c^n times the initial distance plus e/(1-c). An independent residual evaluation
  encloses the root; failure returns none. This is a separate solver reference, not a
  claim that the existing interval trajectory driver has already been replaced.

## Limits and follow-up obligations

Sound whole-domain model enclosures and derivative data remain required. The search
needs supplied candidate boxes and successful certificate evaluation. It does not
establish suitable domain existence for every target or every phase point, or
almost-sure resolution of the full numerical transition. Strict boundary margins and
endpoint convergence are explicit progress hypotheses. The midpoint solver's error
bound requires successful evaluations and a uniform error bound; finite hardware
precision is not sufficient by theorem. The guarded branch's existing exact invariance
proof is unchanged; neither rounded-point invariance nor general AxiomAD model-oracle
realization nor native Rust refinement is established. The broad RMHMC family therefore
remains L0 while its existing scoped L3 contracts are strengthened.

## Validation

New modules compile individually in the pinned Lean/Mathlib environment. Fresh
scoped axiom checks and executable guards, Python regression checks, prior-source and
lock hash comparisons, and Git patch replay are recorded in the accompanying archive.
A fresh full Lake build is not claimed. Only compiled and audited source is committed.

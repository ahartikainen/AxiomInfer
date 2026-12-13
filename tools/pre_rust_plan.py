"""Explicit scope-level test requirements for the Lean-first release gate.

This is a test plan, not a proof status override. Rows describe testable
contracts of actual reference APIs and outstanding integration cases. Related
fixture cases cannot be counted as whole-scope evidence.
"""

# Each row: scope ID -> group-local fixture APIs that exercise part of the
# scope, followed by the additional acceptance requirements. A blank API
# tuple deliberately means no new direct fixture covers that scope.
SCOPES = {
    'finite_mh': (('integerStep','checkedFlux'), 'Enumerate complete finite target/proposal tables including asymmetric and disconnected support; verify exact detailed balance, row sums, zero flux, proposal and acceptance boundaries.'),
    'continuous_mh': (('boxDensityTransition',), 'Integrate actual proposal-generation and density evaluation on normalized continuous examples; test support changes, zero density, singular/invalid density, asymmetric proposals, ties and unresolved interval comparisons.'),
    'hmc_exact': (('boxIntegrate', 'boxPositionRun'), 'Test generated momentum and acceptance tape end-to-end for analytic diagonal and dense Gaussian targets; exact phase reverse and marginal law, zero steps, genuine exhaustion, and source-dependent numerical failure.'),
    'hmc_cache': (('cachedBoxIntegrate',), 'Compare all intermediate states and oracle calls with uncached integration; invalidate on model/position/precision changes, test continuation and zero-length trajectories.'),
    'hmc_error': (('boxIntegrate',), 'Check coordinate enclosures on analytic and stiff nonlinear trajectories at several precision budgets, accumulated error bound and tolerance-gated readout; verify long-run rounded feedback separately.'),
    'categorical_rank': (('boundedRank','selectRank'), 'Enumerate every rank and source word for bounded small capacities, including empty/zero weights, rejected words and boundary ranks; compare exact event counts.'),
    'grid_mh': (('gridMH','roundDown/roundUp'), 'Verify negative rounding and exact ties; enclose the mathematical threshold, accept/reject only on certified comparisons; overlapping bounds must refine.'),
    'word64_mh': (('checkedSub64','gridMH'), 'Test signed extrema and subtraction overflow, checked conversion, same-address arbitrary-integer fallback and agreement with exact grid decision.'),
    'independent_schedule': (('validatedBatch',), 'Every small order/mask, inverse errors, atomic active-lane failure and untouched inactive lanes; compare serial and scheduled multiround traces with identical logical draws.'),
    'ad_tape': (('lookupTape','cacheRead'), 'Change each key field and actual input independently, compare cache hit and fresh evaluation, reset/invalidation, model and provider identity. Native ownership belongs to the later implementation stage.'),
    'nuts': (('buildTree.flatten', 'mergeRank', 'stopDecision', 'checkedGrow', 'checkedStoppedSelect', 'rerootCheck'), 'Enumerate actual stopped dyadic trees and exact reroot candidate law on finite orbits, all directions, depth limits, divergences, cross-subtree U-turns, weighted selection and zero mass; exercise full numerical transition and warmup.'),
    'softabs_rmhmc': (('softAbsEnclose','rootEnclosure'), 'Use zero, repeated and crossing eigenvalues, ill-conditioned and coupled models; check metric/inverse/logdet/derivative/force, both roots, forward/reverse domains, true guard exclusion, momentum and acceptance tapes and concrete progress.'),
    'optimization': (('certifiedArmijo', 'lbfgsStep', 'cgRun', 'boxLBFGS', 'runSteps', 'diagonalRun'), 'Complete smooth convex, anisotropic and nonconvex model runs for gradient descent, L-BFGS and trust-region CG; nonfinite/invalid input and certified failure, history, stationarity and convergence under reviewed assumptions.'),
    'vi': (('meanFieldStep', 'fullRankStep', 'stochasticRun', 'stochasticRun.meanField', 'stochasticRun.fullRank'), 'Run complete mean-field and full-rank variational reference algorithms on known optima and non-Gaussian targets; entropy, pathwise gradient, batch failure, same-noise retries, stochastic schedule, convergence and diagnostics.'),
    'smc': (('resampleBatch', 'normalizedBox', 'essBoxChoice', 'weightStatus', 'annealChoose', 'boxRealRun', 'particleBatch'), 'Test fixed and adaptive annealing and bootstrap filters against exact finite-state enumeration, evidence/variance, mutation laws, ESS/temperature tie, extinction and joint-source completion.'),
    'integer_mh': (('integerAccept','integerStep'), 'Enumerate every valid proposal/acceptance rank for asymmetric matrices and zero-weight targets, plus invalid rank status; compare exact transition matrix, not empirical frequencies.'),
    'rational_interval': (('RatInterval.mul','roundDown/roundUp'), 'Exact endpoint and interior containment for add/subtract/multiply/divide, negative and zero denominator, vector/matrix reduction, large rational input and cancellation.'),
    'exp_interval': (('expEnclose',), 'Check exact zero, wide signed range, range-part and term budgets, high-precision reference, decreasing error and eventual successful domain evaluation.'),
    'local_binary_round': (('nearestEven',), 'Check halfway parity, negative zero policy and exponent/mantissa limits at 24/53/113 bits, subnormal spacing and out-of-range behavior; actual hardware IEEE remains native-stage.'),
    'random_pair_codec': (('packPair',), 'Check maximal legal word, invalid radix/low, collision-free small exhaustive pack/decode; future full logical address format needs its own bound and replay proof.'),
    'hmc_interval_transition': (('boxIntegrate', 'boxPositionRun'), 'Execute actual accepted, rejected and ambiguous phase transitions with identical draw and energy boxes; check zero-length and numerical tolerance; no midpoint-invariance claim.'),
    'nuts_local_numeric': (('stopDecision','mergeRank'), 'All boundary signs including exact zero and overlapping boxes; subtree merge with empty/zero weights and out-of-range rank; same selected rank as flat reference.'),
    'softabs_scalar_numeric': (('softAbsEnclose',), 'Positive alpha, zero and near-zero curvature, parity and large magnitudes; check analytic limits, certified positive result, invalid alpha and insufficient budget.'),
    'scalar_residual': (('rootEnclosure',), 'Analytic affine fixed points, exact zero residual, contraction approaching one, invalid contraction, and interval evaluation failure.'),
    'armijo_numeric': (('certifiedArmijo',), 'Check strict descent and Armijo boundary, failed search, nonpositive steps, overlap and search ordering; prove same candidate and actual objective on success.'),
    'lbfgs_numeric': (('boxLBFGS',), 'Compare two-loop interval output with explicit inverse-BFGS update on small exact SPD matrices, invalid/zero curvature, empty history, cancellation and enclosures across precision.'),
    'vi_numeric': (('meanFieldStep', 'fullRankStep', 'stochasticRun.meanField', 'stochasticRun.fullRank'), 'Check independent mean-field/full-rank affine parameters, lower triangular orientation, empty batch, interval scaling failure and exact reference containment.'),
    'smc_numeric': (('resampleBatch','normalizedBox'), 'Check conditional ancestor counts, no zero-weight ancestor, zero total and uncertain normalization, invalid words and all-or-nothing batch policy.'),
    'smc_fk_step': (('resampleBatch', 'particleBatch', 'boxRealRun'), 'Enumerate complete small joint offspring/mutation law and weighted empirical projection, multistage evidence expectation and extinction using a fixed finite source.'),
    'permuted_reduction': (('vectorSum.permuted',), 'Enumerate finite permutations and masks including empty arrays; compare exact rational sum and each rounded enclosure against high-precision oracle; test cancellation and unequal reduction trees.'),
    'elementary_enclosures': (('sqrtBracket','logSeriesInterval'), 'Check zero/negative and domain-crossing bounds, sqrt squared endpoints, positive log and near-zero inputs, narrowing input and increasing precision, failure versus convergence.'),
    'global_finite_round': (('nearestEven',), 'Independent closest-finite-value oracle at subnormal/normal boundary, binade ties and extreme finite values for binary32/64/128; overflow refusal and no claim about NaN/Inf.'),
    'quadratic_hmc_point': (('boxIntegrate', 'boxPositionRun'), 'Compare actual quadratic HMC point step and midpoint tolerance on analytic diagonal phase, acceptance boundaries and invalid draws; include zero dimension and zero trajectory.'),
    'nuts_ordered_tree': (('buildTree.flatten',), 'Check flattened trajectory, leaf order/endpoints, subtree relation and recursive branch checks, depth 0 and stopped/refined subtree.'),
    'rmhmc_generalized_inverse': (('rootEnclosure',), 'Compare exact generalized leapfrog and inverse on constant metric and coupled analytic model; symmetric local Jacobian, energy, volume, exact round-trip certificates and failure policy.'),
    'rmhmc_vector_residual': (('rootEnclosure', 'vectorRootBox'), 'Test multidimensional contraction with non-diagonal affine map and analytic solution, noncontractive Jacobian, residual radius, whole-box image inclusion and unavailable oracle.'),
    'lbfgs_iteration': (('lbfgsStep', 'runSteps', 'boxLBFGS'), 'Compare bounded exact steps against analytic quadratics, history truncation and positive curvature, rescue path, stationarity, failed candidate search and same-state precision retry.'),
    'finite_particle_step': (('resampleBatch', 'particleBatch'), 'Enumerate actual particleBatch ancestor/mutation draws against independent finite-law table, simultaneous immutable source and invalid rank atomicity.'),
    'vi_pathwise': (('meanFieldStep','fullRankStep'), 'Compare analytic Gaussian ELBO derivatives and full-rank lower entries to independent directional derivatives; fixed noise and integrable expected-gradient conditions; exact mean/variance checks.'),
    'vi_gradient_enclosure': (('meanFieldStep','fullRankStep'), 'Check coordinate gradient bounds and mean readout tolerance with cancellation, empty batch, uncertain gradient or noise, and no silent dropped lane.'),
    'rational_mh': (('rationalProposalInteger', 'checkedRationalMH'), 'Clear exact common denominators independently for rational proposal/target tables; check row normalization, negative weights, zero mass and rank capacities; finite kernel law.'),
    'quadratic_hmc_run': (('boxIntegrate', 'cachedBoxIntegrate', 'boxPositionRun', 'boxPositionRun.split'), 'Compare repeated full quadratic transitions and checkpoint/chunk replay on same tape; coordinate error tolerance and bad draw fails entire run.'),
    'finite_reroot_checker': (('rerootCheck',), 'Exhaustively enumerate small reroot tables, normalized rows and candidate distributions; positive reversible examples and deliberately asymmetric or malformed witnesses.'),
    'diagonal_qp_convergence': (('lbfgsStep', 'diagonalRun'), 'Exact diagonal solution over conditioning and step-size grid; check actual diagonalRun and objective contraction, empty/zero iteration, tolerance ties.'),
    'nuts_certified_stopping': (('stopDecision', 'mergeRank', 'checkedGrow', 'checkedStoppedSelect'), 'Exercise actual checkedGrow and checkedStoppedSelect on all small conservative trees including unresolved descendants, depth limit, invalid rank and exact block law.'),
    'rmhmc_box_run': (('rootEnclosure',), 'Actual numerical generalized step, repeated run and transition enclosure on constant and coupled metrics; failed root budget, reverse-match exclusion and acceptance ambiguity; compare independent exact cases.'),
    'softabs_diagonal_geometry': (('softAbsEnclose',), 'Compare diagonal metric solve/logdet, positive factor and normalized Gaussian conditional to analytic diagonal normal; repeated and zero eigenvalues, near-zero sensitivity and failure.'),
    'real_categorical': (('boxRealSelect',), 'Half-open cells including exact boundaries, zero weights, non-dyadic weights, uncertain prefix and raw-uniform refinement; check exact probability mass.'),
    'smc_real_resampling': (('normalizedBox','resampleBatch'), 'Test actual unquantized real-weight ancestor selection and conditional mutation law, non-dyadic weights, ties, zero/extinction and nested refinement on original source.'),
    'gaussian_rejection': (('gaussianSeriesDecision','gaussianSeriesTrialBox','uniformCell','uniformCell.nested','gaussianSeriesRunBox','gaussianSeriesRunBox.tightening','gaussianSeriesStandardBox'), 'Check real rejection sampler vs fixed tape with sign, ties, first accepted value, exhausted tape, unknown arithmetic, independent vector and zero dimension; audit ideal-source law and no resampling on precision retry.'),
    'dense_softabs_metric': (('softAbsEnclose','rationalSpectralCheck','spectralResidualCheck','wholeBoxSpectralCandidate','determinantBox','inverseLogdetBox','refinedDenseMetricBox'), 'Test rotated SPD and indefinite Hessians, repeated/near-crossing eigenspaces, bad residual/rotation certificate, square root/inverse/logdet and derivative against independent small analytic matrices; require concrete narrowing bounds.'),
    'trust_region_certificate': (('cgRun',), 'Analytic SPD Newton solution and radius boundary, negative curvature, zero gradient, singular HVP, failed trust certificate, monotone model and actual objective decrease.'),
    'smc_fixed_schedule_continuous': (('normalizedBox', 'boxRealRun'), 'Run actual fixed schedule with independent ancestor/mutation tapes; exact finite restriction or analytic Gaussian evidence and weighted empirical projection, all-stage failure, extinction and refinement.'),
    'rmhmc_guarded_precision_transition': (('rootEnclosure','softAbsEnclose'), 'Verify whole fixed branch policy, round trip, domain boundary, legitimate hold vs unknown, exact log-uniform tape and budget monotonicity on complete provider transition. No artificial rejection on failure.'),
    'safeguarded_stationarity_run': (('lbfgsStep','certifiedArmijo','runStationarity'), 'Exercise toleranceStep, safeguarded rescue, history clear, accepted descent, stationary/exhausted/unresolved terminal status and same-state retry; analytic optimum and nonconvex stationarity.'),
    'vi_raw_source_precision_update': (('gaussianSeriesDecision', 'meanFieldStep', 'fullRankStep', 'stochasticRun.meanField', 'stochasticRun.fullRank'), 'Bind actual raw Gaussian batch to update, distinguish genuine exhaustion from unresolved and ensure same noise and unchanged parameter state until certified; complete stochastic run under explicit assumptions.'),
    'smc_adaptive_continuous': (('essBoxChoice','annealChoose','weightStatus','adaptiveBoxRun','adaptivePrecisionRun'), 'Exercise actual adaptive tape/run and compatible schedule, unchanged mutation/ancestor tape, unresolved branch vs valid skip, extinction, ESS tie and evidence law.'),
    'smc_bootstrap_filter': (('normalizedBox','boxRealRun','bootstrapBoxPrecision'), 'Exact small hidden Markov filtering and evidence by independent enumeration across observations, zero likelihood, missing observations, mutation and weighting ordering.'),
    'smc_independent_pilot_annealing': (('annealChoose','essBoxChoice','guardedAnnealPlan','annealProductionPrecision'), 'Separate pilot/production draws, frozen schedule, ordered admissible jumps sum to target temperature, ambiguous earlier candidate never skipped, no admissible candidate and evidence conditional on pilot.'),
    'rmhmc_separable_polynomial_local_step': (('rootEnclosure',), 'Analytic separable polynomial derivatives, exact zero and coupled-free local steps; contraction/region and reverse tests, invalid derivative/metric inputs.'),
    'rmhmc_coupled_polynomial_derivatives': (('coupledDerivativeBox', 'coupledHessianVectorBox'), 'Check coupled polynomial Hessian and third derivatives by independent symbolic differentiation and coordinate perturbations, mixed symmetry, dimension and model identity.'),
    'rmhmc_coupled_dense_hamiltonian_boxes': (('softAbsEnclose',), 'Compute coupled polynomial metric and derivative/force/velocity/energy enclosures with analytic small matrices and crossing eigenvalues; check failure, residual certificate and narrowing.'),
    'rmhmc_coupled_local_step_refresh': (('rootEnclosure','softAbsEnclose'), 'Exercise actual model-bound coupled implicit step and same metric momentum refresh on known model; branch and reverse uniqueness, whole position transition, genuine exhaustion vs numerical failure.'),
}

# Native-only parts must not be required to exist before the first Rust
# implementation. For mixed obligations the pre-Rust reference contract is
# still a blocker; the actual machine correspondence is a later gate.
OBLIGATION_STAGE = {
    'AD01': 'reference_contract_and_provider_plan_then_native_binding',
    'AD02': 'reference_contract_then_native_lifetime',
    'E01': 'ideal_source_and_address_contract_then_native_rng',
    'E02': 'serial_schedule_contract_then_native_parallel',
    'E03': 'backend_contract_then_native_gpu',
    'F01': 'reference_error_contract_then_native_ieee',
    'L401': 'native_only',
    'B01': 'freeze_validation_protocol_before_rust',
    'B02': 'native_only',
}

# Tests unavailable until a concrete executable/reference is supplied. They
# remain explicit acceptance targets, never mocked into successful results.
REMAINING_SUITES = {
    'model-oracles': ('reference', 'Analytic model/gradient/HVP/Hessian/third derivatives on zero-, one- and high-dimensional models; validate model identity, shape, coordinate order, branch, invalid support, precision and finite enclosures.'),
    'dense-rmhmc-convergence': ('reference', 'Repeated/crossing eigenvalues, rotated matrices, ill-conditioned solves, certified derivative narrowing, concrete implicit-root convergence, whole fixed-policy completion and joint source law.'),
    'adaptation': ('reference', 'Dual averaging and mass adaptation: deterministic warmup trace, zero/short warmup, windows, singular covariance, frozen state at production boundary, no posterior sample contamination.'),
    'complete-nuts': ('reference', 'Actual dynamic tree and reroot law: all stopping/depth/direction choices, divergence, log weights, candidate distribution and termination on a fixed tape.'),
    'complete-optimization': ('reference', 'Full reference optimizers on SPD, rank-deficient, Rosenbrock and saddle models; line-search budget, curvature rejection, negative curvature, tolerance and stationarity, no false global optimum.'),
    'complete-vi': ('reference', 'Complete stochastic mean-field/full-rank VI on analytic Gaussian optimum and nonlinear model, fixed-noise gradient checks, integrability/step schedule, numerical error and genuine exhaustion.'),
    'complete-smc': ('reference', 'Exact finite HMM, analytic evidence, adaptive annealing and bootstrap run, conditional mutation/resampling, ESS, extinction and evidence/variance law with independent pilot.'),
    'ideal-source': ('reference', 'Measurable uniform and sign source, tie null sets, finite capped Gaussian and categorical refinement, logical draw address replay and independence hypotheses.'),
    'model-validation': ('reference', 'Freeze analytic and SBC cases, independent reference moments/evidence/gradient checks, confidence thresholds and deterministic seeds; distinguish error of reference oracle from inference error.'),
    'checkpoint': ('reference', 'Specify actual state/config/model and logical source state, prefix/suffix equivalence, warmup boundary, failure atomicity and reject incompatible restore.'),
    'provider-binding': ('native', 'Pin AxiomAD revision and prove actual FFI and source/IR binding, output bounds, graph identity, ownership/reset, error and layout contracts.'),
    'native-numerics': ('native', 'IEEE binary32/64/128 or explicitly supported subset, rounding and special values, overflow/underflow, signed zero, subnormal/FTZ, FMA, math-library and reduction order under exact target flags.'),
    'native-randomness': ('native', 'Implement chosen generator, known-answer vectors, bounded counter packing and overflow, independent logical streams/replay, distribution error assumptions and statistical batteries.'),
    'native-execution': ('native', 'Source/IR and all-input refinement of serial implementation, then ownership/race/exception/mask/reduction/transfer proofs for claimed parallel/GPU capabilities.'),
    'native-validation': ('native', 'Re-run portable fixtures and independent analytic/SBC tests on actual implementation, mutation tests, reproducible performance against nuts-rs and other baselines only after correctness gates.'),
}

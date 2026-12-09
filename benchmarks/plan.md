# Benchmark protocol: AxiomInfer vs nuts-rs

No benchmark numbers are claimed in the initial patch. Lean-first work comes
before native performance tests. Reference implementation: pymc-devs/nuts-rs
(https://github.com/pymc-devs/nuts-rs); pin commit/version when building the
harness. Its NUTS baseline is not an implementation of SoftAbs RMHMC or SMC.
Compare posterior accuracy across methods; direct throughput comparisons must
state algorithm differences. Same model, coordinate transform, data, precision,
initialization, target acceptance and measurement protocol whenever applicable.
Use the same model implementation / AD provider for controlled sampler comparison
and separately record end-to-end comparisons with each native provider.

1. Normal: iid dimensions 1, 10, 100, 1000; correlated SPD Gaussian with
   condition numbers 1, 1e2, 1e4. Analytic gradients, covariance and samples.
2. Bernoulli: beta(2,3) prior, Bernoulli likelihood with observed successes/failures;
   posterior beta(2+k,3+n-k); logit transform and Jacobian. Also logistic GLM.
3. GLMs: Gaussian regression (known noise, normal prior, analytic posterior),
   Bernoulli-logit and Poisson-log with fixed synthetic standardized design.
   Include correlated features and near-separated logistic data. Reference with
   analytic results where available and independent long runs/quadrature otherwise.
4. GP: zero-mean RBF GP regression with Gaussian noise; fixed hyperparameters
   (analytic conditional posterior) then infer log amplitude/length/noise with
   explicit priors, Cholesky solves, no explicit inverse. Sizes 32, 128, 512.
   For hyperparameters use independent high-accuracy reference.
5. Stress: Neal's funnel, ill-conditioned normal, near-zero/clustered Hessian
   eigenvalues, support boundaries and extreme log densities. Not speed-only.

Report seed, model/data hash, software revisions, compiler and flags, OS,
hardware, CPU threads, GPU device/driver, precision and plan. Separate setup,
compile, warmup, sampling, transfer/storage and diagnostics. Test 1,4,8,16
chains (GPU larger batches only where sensible), identical chains per comparison;
record peak host/device memory and model evaluations. Run multiple seeds with
confidence intervals. Report bulk/tail ESS/s, ESS/gradient, R-hat, MCSE,
divergences, acceptance, tree-depth saturation, energy/BFMI, posterior mean and
covariance error; SBC and exact/reference moment/invariance tests. For
optimization/VI report objective, stationarity, ELBO, approximation error and
wall time; SMC report ESS, log normalizer error and estimator variance.

Correctness gates precede speed. Separate tolerances calibrated by Monte Carlo
error, numerical error bounds and test power (do not demand same trajectories
for different algorithms). Use paired inputs and random-address replay for
backend equivalence only when the exact transition and RNG semantics match.
Compare binary32/64/128 against high precision on adversarial cases; report
unsupported operations honestly. Freeze benchmark models, seeds and data before
performance measurements. Future PosteriorDB expansion after core targets.

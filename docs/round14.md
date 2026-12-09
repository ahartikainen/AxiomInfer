# Round 14 — Implement checked truncated Newton-CG and convergence budget

## Scope

Exact rational Cauchy-ray and bounded truncated Newton-CG HVP iteration; returned step preserves trust radius and non-increase of rational model; executable outer quantitative acceptance, stationary output bound and accepted-run stationarity budget.

## Limits

Correct objective, model-improvement and gradient enclosures supplied; HVP candidate generation is bounded and may be unresolved. No dimension-step CG termination, exact boundary/subproblem optimum, guaranteed acceptance/radius adaptation, or general L-BFGS convergence.

No Rust code or native L4 claim. Use `python tools/audit_proofs.py` for full CI audit. The accompanying scoped validation evidence records freshly compiled modules, new theorem axiom dependencies and new guards; unchanged baseline source retains its previous evidence.

`trustNewtonStep` uses a primary bounded HVP candidate and conservative rational Cauchy fallback. Every progress output has actual descent of at least rate times the squared real gradient norm. Summing this bound gives a finite accepted-run stationarity result under a lower objective bound. This is not a guarantee of accepted progress.

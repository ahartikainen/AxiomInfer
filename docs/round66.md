# Round 66: retain automatic-root evidence and restore full project names

Round 65 Actions run `48838517641`, attempt 1, at commit
`461d0b85fe3f70283a88bcd2d9cce33dc4ae7892` reports
`rm_root_provider_reference_kernel_checked`. The four extension modules,
15 theorem axiom reports and smoke file passed. The core dependency build
and nested 20-theorem RMHMC and 13-theorem HMC provider audits also passed.

The original supplied archive and source-bound receipt are retained under
`verification/`. Run `python -m tools.retain_rm_root_provider_audit` to
recheck registry, toolchain, module, log and nested dependency evidence.
The nested validation uses a temporary projection of the uploaded files
and the already checked local prior registry and receipt. This is not a
fresh Lean kernel execution or a signed attestation.

New manual Actions workflows and artifact names use the full AxiomInfer
name. Existing Lean import paths, including the opt-in provider and proof
modules, remain unchanged because they are part of the checked sources.
Historical evidence filenames and the verification context remain unchanged.
The prior 277 accepted exploratory targets remain complete.

No new mathematical claims or native L4 certifications are made. The next
technical target is a forward/reverse local-branch certificate tied to the
model-bound generalized leapfrog equations, then trajectory refinement.

# Companion Lean 4 formalization and exact-rational verification suite

**Funding.** I personally funded this research for Null Limit Co.

**Contributions.** I directed the testing and review of the results reported in this paper.

**AI assistance.** I used ChatGPT (OpenAI), Claude (Anthropic), and Gemini (Google) to help develop and check the mathematical arguments, Lean 4 formalization, and code, and to prepare the manuscript.

## Scope of the ancillary supplement

This supplement contains two independent verification artifacts with distinct mathematical scopes:

1. **`anc/lean/` — Machine-checked Lean 4 formalization of Sections 1–4 (Appendix A is not formalized in Lean).**
   The stationary-profile definitions, lemmas, main theorem, and linear-growth counterexample in Sections 1–4 of `paper.tex`—Theorem 1 (`euler_c1_liouville`), Corollary 2 (`spin1_tail_exclusion`), the Liu-normalization equivalence of Section 1 and Remark 4 (`liu_normalization_equiv`) together with the concrete `(-1/10, 11/10)` Elgindi-regime sample check (`elgindi_outside_scope`, matching Table 1 Check 7.1 rather than quantifying over all `lambda > 1`), Lemma 5 (`build_complete_c1_flow`, `backward_confinement_and_omega_limit`), Lemma 6 (`drift_head_gradient_identity`, `drift_head_monotone_and_limit_eq`, and `build_c1_cauchy_weber`, formalized via Stokes' theorem on convected squares `[0, r]^2` in `C1EulerLiouville/SquareStokes.lean` and `C1EulerLiouville/CauchyWeberConstruction.lean`), Lemma 7 (`bad_eq_neg_real_part_eigenvalue`, `bad_eq_rank2_and_simple_zero`, `rank2_singleton_discharge`), Lemma 8 and the harmonic gradient bound (`adapted_splitting_discharge`, `bad_basin_measure_zero_and_curl_zero`, and `build_harmonic_gradient_bound`, formalized via `(1 - |z|^2)` chord integration by parts and inward `C^3` mollification at radius `(2/3)R` in `C1EulerLiouville/HarmonicMeanValue.lean`, `C1EulerLiouville/SmoothMollifier.lean`, and `C1EulerLiouville/HarmonicEstimate.lean`), and Proposition 9 (`linear_control_all_ab`, `linear_control_bounded_backward_iff`, `linear_control_5_9_4_9`), plus algebraic witness identities corresponding to Checks 7.1–7.3 (`C1EulerLiouville/AlgebraAndSuite7.lean`)—are formalized without `sorry` or custom axioms in Lean `4.33.1` (`leanprover/lean4:v4.33.1`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`) across `39` modules and `42` frozen exported signatures (`anc/lean/FROZEN-SIGNATURES.json` and `anc/lean/C1EulerLiouville/AuditM3.lean`). Every exported declaration's transitive dependency closure uses only Lean's standard foundational axioms `{propext, Classical.choice, Quot.sound}`.

2. **`anc/verify_o1_suite7_v3.py` and `anc/suite7_v3_results.json` — Exact-rational verification suite (Checks 7.1–7.7).**
   The unsteady suitable-weak Navier–Stokes parent propositions in Appendix A (Propositions 10 and 12) are **not** formalized in Lean. Their parabolic-window scaling exponents, exact polynomial packet integration-by-parts witness, zoom smallness exponents (`S = T^{1/6}`), and radial pure-swirl orthogonality fixtures (Checks 7.4–7.7), alongside finite exact-rational sample and grid checks for Sections 1–4 (Checks 7.1–7.3), are verified in Python 3 standard-library `fractions.Fraction` arithmetic with zero floating-point tolerances.

## Reproducing the Lean 4 formalization (`anc/lean/`)

Requires `elan` with toolchain `leanprover/lean4:v4.33.1` and Python 3 (with assertions enabled). Extract `paper-source.zip`, fetch precompiled Mathlib `.olean` artifacts once (or build `Mathlib` locally), and run `verify_lean.py`:

```sh
cd anc/lean
lake exe cache get
python3 -I -B verify_lean.py
```

`verify_lean.py` checks the pinned SHA-256 digests of `FROZEN-SIGNATURES.json`, `C1EulerLiouville/Defs.lean`, `C1EulerLiouville/AnalyticBridge.lean`, and `review/Walk.lean`, checks the exact `39`-module file inventory (`EXPECTED_LEAN_RELPATHS`, rejecting any unlisted `.lean` file), verifies that `C1EulerLiouville/AuditM3.lean` matches the Lean module rendered from `FROZEN-SIGNATURES.json` byte-for-byte, runs a source-level forbidden-token lint across the `39` modules, compiles all `39` modules with `--wfail`, checks `#print axioms` on all `42` exports under `-DwarningAsError=true -DautoImplicit=false`, traverses the transitive `env.checked` constant dependency closure of the `42` exported roots via `review/Walk.lean` (`54,291` reachable constants on the pinned Mathlib build, confirming that the `42` exports depend only on `{propext, Classical.choice, Quot.sound}`), and replays all `39` modules in `leanchecker`. A successful run prints:

```text
LEAN_M3_VERIFY_PASS: 42/42 exports, 39/39 leanchecker replays, 54291 reachable constants, 0 warnings
```

## Reproducing the exact-rational suite (`anc/verify_o1_suite7_v3.py`)

Run from the extracted archive root using Python 3 standard library only:

```sh
SUITE7_OUT_JSON=repro_suite7.json python3 -I -B anc/verify_o1_suite7_v3.py
```

The SHA-256 digest printed in `paper.tex` for `anc/suite7_v3_results.json` is the digest of the whole archived file. Re-running with `SUITE7_OUT_JSON` executes all eight checks (`7.1`, `7.2`, `7.2b`, `7.3`, `7.4`, `7.5`, `7.6`, `7.7`), writes canonical LF-delimited UTF-8 JSON matching `anc/suite7_v3_results.json` on all fields except the informational interpreter-specific `python_version` string, and prints `SUITE_7_V3_PASS`. Both `verify_lean.py` and `verify_o1_suite7_v3.py` refuse `-O` and `-OO` optimized Python invocations with exit code `2` so `assert` statements cannot be stripped.

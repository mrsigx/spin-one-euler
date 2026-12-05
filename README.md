# Critical spin-one Euler tails and terminal estimates for a Navier-Stokes parent

[![Verification Suite & Lean 4 Kernel Replay](https://github.com/mrsigx/spin-one-euler/actions/workflows/verify.yml/badge.svg)](https://github.com/mrsigx/spin-one-euler/actions/workflows/verify.yml)

**Brandon Hacker, Null Limit Co**  
Public preprint, December 1, 2026. Version 1.1.0 (prior release: [v1.0.0](https://github.com/mrsigx/spin-one-euler/releases/tag/v1.0.0), November 29, 2026).

[Read the paper (PDF)](paper.pdf) · [Download the source, Lean 4 formalization, and checker (ZIP)](paper-source.zip) · [Null Limit publication](https://nulllimit.co/publications/spin-one-euler/)

This is a research preprint. Lean checks the stated stationary Euler formalization in Sections 1–4; the unsteady Navier–Stokes parent results in Appendix A are not formalized in Lean. The automated checks are not an independent referee report on the full paper.

## Result

This companion studies a rotating velocity tail. It asks whether the tail can belong to a stationary Euler profile and what an unsteady Navier–Stokes parent would have to supply near terminal time.

Dylan Z. Liu proved that a global sublinear C¹ stationary Euler similarity profile is spatially constant below the half-scaling exponent. This paper presents his three-dimensional proof with an alternative expanding-cone argument and a strain estimate. At similarity exponent 4/9, the theorem rules out global C¹ stationary completions of the specified spin-one tail.

Sections 1–4 (Theorem 1, Corollary 2, Lemmas 5–8, and the linear-growth counterexample of Proposition 9, together with the Liu-normalization equivalence, the `(-1/10, 11/10)` Elgindi-regime sample check, and algebraic witness identities) are accompanied by a machine-checked Lean 4 (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) formalization in [`anc/lean/`](anc/lean/) (`39` modules, `42` frozen exported signatures, zero `sorry` or custom axioms, replayed with `leanchecker` and transitive root dependency-closure traversal).

For an unsteady parent with the stated scale-invariant dissipation and uniform weak-L<sup>12/5</sup> bounds (Appendix A, not formalized in Lean), a nonzero terminal tangent requires positive inward energy flux. The paper distinguishes that necessary condition from the existence of a parent that produces the tangent. The general terminal-tangent question remains open.

[Dylan Z. Liu’s stationary-profile theorem](https://doi.org/10.5281/zenodo.23461703)

## Reproduce the Lean 4 formalization (`anc/lean/`)

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.33.1`) and Python 3:

```sh
cd anc/lean
lake exe cache get
python3 -I -B verify_lean.py
```

`verify_lean.py` checks pinned SHA-256 digests and the `39`-module inventory, verifies `C1EulerLiouville/AuditM3.lean` against `FROZEN-SIGNATURES.json`, runs a forbidden-token lint, builds all `39` modules with `--wfail`, checks `#print axioms` on all `42` exports (`⊆ {propext, Classical.choice, Quot.sound}`), runs `review/Walk.lean` (`54,291` reachable constants on the pinned Mathlib build), and replays all `39` modules in `leanchecker`.

## Reproduce the exact-rational suite (`anc/verify_o1_suite7_v3.py`)

From the repository root or extracted `paper-source.zip`, run with Python 3 (standard library only):

```sh
SUITE7_OUT_JSON=repro_suite7.json python3 -I -B anc/verify_o1_suite7_v3.py
```

The checker executes all eight groups of exact-rational checks (`7.1`–`7.7`, including the Appendix A scaling, packet, and pure-swirl fixtures) and prints `SUITE_7_V3_PASS`. See [`anc/README.md`](anc/README.md) and the [v1.1.0 checksums](https://github.com/mrsigx/spin-one-euler/blob/v1.1.0/SHA256SUMS).

## Credits

Brandon Hacker authored the manuscript, personally funded this research for Null Limit Co, and directed the testing and review. He used ChatGPT (OpenAI), Claude (Anthropic), and Gemini (Google) to help develop and check the mathematical arguments, Lean formalization, and code, and to prepare the manuscript.

## License

- **Lean 4 formalization and Python verification code (`anc/`, `.github/`):** Licensed under either [Apache License, Version 2.0](LICENSE-APACHE) or [MIT License](LICENSE-MIT), at your option.
- **Manuscript (`paper.tex`, `paper.pdf`):** Licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CC-BY-4.0).

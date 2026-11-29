# Critical spin-one Euler tails and terminal estimates for a Navier-Stokes parent

**Brandon Hacker, Null Limit Co**  
Public preprint, November 29, 2026. Version 1.0.0.

[Read the paper (PDF)](paper.pdf) · [Download the source and checker (ZIP)](paper-source.zip) · [Null Limit publication](https://nulllimit.co/publications/spin-one-euler/)

## Result

This companion studies a rotating velocity tail. It asks whether the tail can belong to a stationary Euler profile and what an unsteady Navier–Stokes parent would have to supply near terminal time.

Dylan Z. Liu proved that a global sublinear C¹ stationary Euler similarity profile is spatially constant below the half-scaling exponent. This paper presents his three-dimensional proof with an alternative expanding-cone argument and a strain estimate. At similarity exponent 4/9, the theorem rules out global C¹ stationary completions of the specified spin-one tail.

For an unsteady parent with the stated scale-invariant dissipation and uniform weak-L<sup>12/5</sup> bounds, a nonzero terminal tangent requires positive inward energy flux. The paper distinguishes that necessary condition from the existence of a parent that produces the tangent. The general terminal-tangent question remains open.

[Dylan Z. Liu’s stationary-profile theorem](https://doi.org/10.5281/zenodo.23461703)

## Reproduce the checks

Extract the source archive. From its root, run the command below with Python 3. The checker uses the standard library and prints eight groups of exact-rational checks. Compare the output with anc/suite7_v3_results.json. The python_version field identifies the interpreter used.

```sh
python -I -B anc/verify_o1_suite7_v3.py
```

Use assertions-enabled Python. The checker refuses -O and -OO. [File checksums](SHA256SUMS).

## Citation

Brandon Hacker. *Critical spin-one Euler tails and terminal estimates for a Navier-Stokes parent*. Null Limit Co, 2026. Version 1.0.0. [Release record](https://github.com/mrsigx/spin-one-euler/releases/tag/v1.0.0).

## Credits

Brandon Hacker personally funded this research for Null Limit Co and directed the testing and review. He used OpenAI and Anthropic models to check mathematical arguments and the verification supplement, Google Antigravity to coordinate reviews of an earlier draft, and OpenAI tools to help prepare the manuscript.

[Three-paper reading guide](https://nulllimit.co/publications/#fluid-preprints) · [Funded follow-up work](https://nulllimit.co/#consulting)

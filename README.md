# Block permanents with diagonal blocks of rank one

**Samuil Petkov** · [Hexagon 2612.01706v1](https://hexagonmath.org/2612.01706v1) · [Lean sources](ExtensionD/) · [Arithmetic checks](anc/)

For a positive semidefinite block matrix, compare the permanent of the matrix of block permanents with the permanent of the original matrix. Passing to the absolute values of the block permanents gives an intermediate expression. The [rank-one proof](ExtensionD/RankOneDiagonalMarcus.lean) uses this intermediate expression to track equality as well as the inequalities.

## What the proof covers

**The main comparison in Lean requires analytic inputs.** Inspect `GaussianSubharmonicBoundRankOne` and `AnariRezaeiEntropyBound` in the theorem context. The equality statement also has a nonzero-diagonal hypothesis. The proof does not cover arbitrary ranks of the diagonal blocks.

## Rebuild and inspect the proof

Install Git and [Elan](https://github.com/leanprover/elan). Run the following in a fresh checkout. A short checkout path helps on Windows. The toolchain is Lean 4.36.0 and the [dependency manifest](lake-manifest.json) pins [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

~~~sh
lake exe cache get
lake build Solution
lake env lean ExtensionD/VerifyAxioms.lean
~~~

[Solution.lean](Solution.lean) imports the proof library. The [audit](ExtensionD/VerifyAxioms.lean) has 100 probes. Check each report for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The exported statements can have substantive mathematical hypotheses even when the reports contain only standard axioms.

## Reproduce the supporting calculations

Use a fresh Python 3 environment with assertions enabled. Some checks are computationally intensive.

~~~sh
python -m pip install numpy sympy mpmath
python -I anc/verify_extension_d.py
~~~

The script checks polynomial and rational estimates, then runs numerical tests. The sampled tests do not discharge the two analytic hypotheses.

## Errata and deviations

[The coverage note](docs/ERRATA-AND-DEVIATIONS.md) records one scope comparison and no verified source errata.

## Attribution and reuse

Cite Samuil Petkov, [the preprint and its disclosure](https://hexagonmath.org/2612.01706v1) and the commit used. This public snapshot contains the proof sources and excludes the separate exercise statements with proof holes. The Lean project retains its [Apache 2.0 license](LICENSE). The deposited ancillary material is reproduced under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper reports substantial AI assistance.

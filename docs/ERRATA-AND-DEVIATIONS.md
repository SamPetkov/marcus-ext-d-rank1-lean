# Errata and deviations

**Source** · [Samuil Petkov, Hexagon 2612.01706v1](https://hexagonmath.org/2612.01706v1)

The comparison covers the hypotheses of the results exported from [the solution](../Solution.lean) and [the library](../ExtensionD/). We count a source error only when the text can be shown to assert a false statement. There are **zero source errata recorded and one scope note**. This record makes no priority or peer-review claim.

## Formal scope

**The main comparison in Lean requires analytic inputs.** Inspect `GaussianSubharmonicBoundRankOne` and `AnariRezaeiEntropyBound` in the theorem context. The equality statement also has a nonzero-diagonal hypothesis. The proof does not cover arbitrary ranks of the diagonal blocks.

The theorem signatures determine what a Lean application must provide. An axiom report does not enumerate hypotheses passed as arguments.

# How much space does it take to hide the arrow of time?

[Paper on Hexagon](https://hexagonmath.org/2612.07315v1) · [Independent statements](ArrowTimeChallenge.lean) · [Proofs](ArrowTime/Results.lean) · [Sources](../sources/README.md)

**Which observers can tell time forwards from backwards?** On a screen of width *w* and length *L*, each light uses nearby data and then flips independently with probability 1/100. A viewer may inspect a fixed positive fraction of each frame, choosing each site after seeing earlier answers. Blindness means that the two directions give exactly the same law for every finite transcript. A second viewer sees two whole frames and guesses the direction under equal prior probabilities.

The proofs cover Theorem 1, its shape and range consequences, the strip estimate and Proposition 10. All use the hypotheses of the paper. The individual numerical examples, Python checks and separate statements of the other intermediate lemmas are outside this selection.

## Results

Each name below belongs to the namespace `ArrowTime`. The constructions share one positive viewing fraction, `fraction`. The order estimates combine a bound for every eligible movie with an attainable bound at the same scale.

| Lean name | Paper | Conclusion |
| --- | --- | --- |
| `strip_estimate` | Lemma 2 | For fixed two-frame tests, the strip entropy bound with noise factor 99⁻²ʳʷ and any covering block count. |
| `lower_bound` | Theorem 1(1) | At each positive viewing fraction α the least error is at least exp(−Cα rw) for all sufficiently long screens, uniformly in width and range. |
| `chance` | Theorem 1(1), chance limit | Error tends to one half if 2rw log 99 ≤ θ log L eventually for some fixed θ < 1. |
| `construction_bound` | Theorem 1(2) | For one fixed positive fraction and all shapes, uniform frames and error at most exp(−crw) once r ≥ r₀ and rw ≥ C log L. |
| `optimal_exponent` | Theorem 1, variable range | Above a constant times max{1, (log L)/w}, the optimal negative log error has order rw. |
| `least_shared_range` | Theorem 1, least range | The least range for error at most 1/4 has order max{1, (log L)/w}, uniformly in the width. |
| `bounded_range` | Theorem 1, bounded range | Vanishing error at some fixed positive viewing fraction with bounded range is possible exactly when w = Ω(log L). |
| `thin_family` | Theorem 1, subsequence | Below this width condition, every bounded range family with a fixed positive viewing fraction has a subsequence with error tending to one half. |
| `width_exponent` | Theorem 1, fixed range | When w = Ω(log L), a fixed range suffices and the optimal negative log error has order w. |
| `square_order` | Theorem 1, squares | For a square with N lights the optimal negative log error has order √N at a suitable fixed range. |
| `logarithmic_order` | Theorem 1, logarithmic width | For w/log L tending to δ in (0,1], the required fixed range for vanishing error has order 1/δ with absolute comparison constants. |
| `private_seeds` | Proposition 10 | With private seeds at the same fraction α*, any advantage requires 2r+1 > α*L. Range L gives error at most exp(−wL/128) for wL ≥ 34. The least range for error at most 1/4 has order L. |

## Reading the proof

[Observation](ArrowTime/Observation.lean) proves that half the overlap of the forward and reversed laws is the smallest error over all randomized guesses. [Viewer](ArrowTime/Viewer.lean) encodes the adaptive choices by trees with a depth bound per frame. The viewer retains the full history across frames. Equality for all these viewers extends to independent randomized choices by averaging over the random tape.

[GeneralMovie](ArrowTime/GeneralMovie.lean) allows arbitrary independent measurable seeds on a rectangle without wraparound. Only finitely many old and new frames are possible. Matching the integrals for each pair of frames lets us replace one seed distribution at a time by a finite one, preserving every transition probability. [GeneralRule](ArrowTime/GeneralRule.lean) preserves locality and the private-seed restriction in this step. This is why the definitions of the least ranges can use finite seed spaces.

[StripBound](ArrowTime/StripBound.lean) controls how much a strip remembers. [Construction](ArrowTime/Construction.lean) supplies the movies for the opposite bound. [PrivateRange](ArrowTime/PrivateRange.lean) keeps the old neighborhood available even when each light sees only its own fresh seed. The proofs choose explicit constants. The viewing fraction is small and the sharp transition constant remains open.

## Checking the proofs

From this directory with Lean 4.36.0, the pinned dependencies, leanexport and Comparator available, run

```sh
lake exe cache get
lake --wfail build ArrowTimeSolution
sh compare.sh
```

The script exports the independent statements and the solution and compares the twelve declarations in [comparator.json](comparator.json). Only the statement module contains proof placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [formalization.yaml](formalization.yaml) for source attribution, the use of AI and the correspondence to the paper.

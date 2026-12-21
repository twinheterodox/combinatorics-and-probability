# One lighter label in Letac’s dice problem

[Paper on Hexagon](https://hexagonmath.org/2612.03716v1) · [Statements](LightLabelChallenge.lean) · [Proofs](LightLabel.lean) · [Scope and credits](formalization.yaml)

With one lighter label, Lean rules out every arithmetic progression of most likely labels. For a uniform sum it proves symmetry, spacing, the degree and leading coefficients of the minimal polynomial, and at least two most likely labels on each side. The partner needs at least 303 labels, including 301 lighter labels carrying at least eleven distinct probabilities.

## Results for probability dice

The six statements below use finite sets of integer labels with positive probabilities summing to one on each die. The probability of an attainable total is the sum of products over pairs that give it. Gaps and repeated totals are allowed. All six results assume one lighter label on the first die. After Theorem 1 the sum is assumed uniform on its support.

| Paper | Lean declaration | Conclusion |
| --- | --- | --- |
| Theorem 1 | `LightLabel.no_progression` | If exactly one label on the first die has less than maximum probability, an arithmetic progression of most likely labels rules out uniform sums for every partner, with arbitrary integer start, positive step and length. |
| Theorem 2, symmetry | `LightLabel.reflection` | If the sum is uniform, reflection about the midpoint of the full range of the first die preserves its most likely labels. |
| Theorem 3 | `LightLabel.end_units` | At least two most likely labels lie strictly on each side of the unique lighter label. |
| Theorem 2, spacing | `LightLabel.spacing` | The first and last gaps between most likely labels are equal and minimal. No consecutive gap is a nonconsecutive difference. |
| Theorem 2, algebraic weight | `LightLabel.weight_polynomial` | The lighter probability divided by the maximum is an algebraic integer of degree d ≥ 5. Its monic minimal polynomial starts with coefficients 1, −1, 1, −1. |
| Corollary 4 | `LightLabel.partner` | The second die has at least 303 labels and at least 301 below its maximum probability. These lighter labels carry at least eleven distinct probabilities. |

## How the proof works

We translate the least label to zero and scale each die by its largest probability. Call a label of weight one a unit. A uniform sum gives a product of two polynomials with coefficients zero or one. Reversing an integer factor gives another such polynomial. Comparing the two products forces symmetry and determines the first gaps. [Progressions](LightLabel/Progressions.lean) and [Structure](LightLabel/Structure.lean) give the exclusions and the constraints on the lighter weight.

The count of eleven probabilities comes from [distinct coefficient levels](LightLabel/Values.lean). For degree at least 52, [three bands of positions from each end](LightLabel/Positions.lean) give at least 6d − 11 lighter labels. Through degree 51, the proof bounds the total normalized weight using a finite coefficient recurrence and exact integer inequalities. [CountLabels](LightLabel/CountLabels.lean) combines the two estimates. [Partner](LightLabel/Partner.lean) transfers the bounds to the original dice. All estimates are checked in Lean.

## Auxiliary results

These three earlier statements in [Basic](LightLabel/Basic.lean) work in the normalized symmetric setting. The probability results above derive symmetry.

- `LightLabel.chain` — For units x < y, the second weight at t + y − x equals a if x and y are consecutive and zero otherwise. Here t is the unique lighter position and a is its weight. Lemma 6, symmetric unit sets.
- `LightLabel.gap_bounds` — The first and last gaps are equal and minimal. A difference between nonconsecutive units cannot equal a consecutive gap. Lemma 6 and the spacing conclusions of Theorem 2, symmetric unit sets.
- `LightLabel.mass_bound` — Each positive second weight b(i) has at least one helper. If k(i) counts the units u with b(i + t − u) positive, then ∑ b(i) ≤ ∑ k(i)b(i) ≤ λ, where λ counts the second weights strictly between zero and one. Lemma 14, combinatorial inequalities.

The illustrative examples are outside this selection.

## Credits

The proof for two most likely labels uses Alessandro Baravelli’s [The unfair 0–1 polynomial conjecture for trinomial factors](https://hexagonmath.org/2611.00674v3). The 14 files in [Trinomial](LightLabel/Trinomial) are adapted from [Baravelli’s v3 sources](https://github.com/esonde/unfair-polynomials-conjecture/tree/eb51634eb8a76db0957e257427493915fb85d206/lean/v3/Trinomial) under the [Apache 2.0 license](LICENSE). We relocated the imports and ported the proof from Lean 4.35.0-rc2 to 4.36.0. In Projection we use AddMonoidAlgebra.coeffAddEquiv directly. [Interior](LightLabel/Interior.lean) applies the rechecked Trinomial.FractionalCase.impossible to the second die.

The probability and coordinate lemmas in Letac and LetacValues come from our earlier [dice formalization](https://github.com/twinheterodox/combinatorics-and-probability/tree/fe0a0e5a91a046b98721328e2530f933e9b3e063/letac-unfair-dice/lean) and [probability values formalization](https://github.com/twinheterodox/combinatorics-and-probability/tree/fe0a0e5a91a046b98721328e2530f933e9b3e063/letac-probability-values/lean). We relocated imports under LightLabel, removed four trailing blank lines and checked these files with this package.

See [source details](PROVENANCE.md).

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build LightLabelSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.

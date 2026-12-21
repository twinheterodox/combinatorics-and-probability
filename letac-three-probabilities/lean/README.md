# Three probability values in Letac’s dice problem

[Paper on Hexagon](https://hexagonmath.org/2612.03877v1) · [Statements](DiceCrossingChallenge.lean) · [Proofs](DiceCrossing.lean) · [Scope and credits](formalization.yaml)

For two finite integer dice with at most three probability values each, suppose the sum is uniform on attainable totals. If either die is unfair, the probabilities on each die form a basis of the same cubic field with one real embedding, and some total has at least five representations. If all totals have at most four representations, both dice are fair and every attainable total is unique.

## Results for probability dice

Each die has a finite, nonempty set of integer labels, with positive probabilities summing to one. The two dice are independent. For each attainable total, we add the products of probabilities over the pairs giving that total. These sums must all agree. Each die uses at most three distinct probabilities. There is no bound on the number of labels.

| Paper | Lean declaration | Conclusion |
| --- | --- | --- |
| Theorem 1 | `DiceCrossing.field_of_probabilities` | If either die is unfair, each die uses exactly three probabilities. Each triple is a rational basis for the same cubic field, and this field has exactly one real embedding. |
| Theorem 2 | `DiceCrossing.five_for_unfair` | If either die is unfair, some total occurs for at least five distinct ordered pairs of labels. |
| Theorem 2, equivalent formulation | `DiceCrossing.fair_and_unique` | If no total occurs for more than four ordered pairs of labels, both dice are fair and every attainable total occurs for exactly one pair. |

## How the proof works

For [Theorem 1](DiceCrossing/FieldBound.lean), scale each die by its largest probability. If a fourth independent field element were needed, the first few coefficient identities would force the first labels of the new weights into a short list of positions. The proof rules out those positions by exact polynomial identities. It then [recovers the probabilities](DiceCrossing/ProbabilityBasis.lean) from the scaled weights and proves that each triple is a basis. The bound of four representations plays no part here.

For [Theorem 2](DiceCrossing/FiveRolls.lean), suppose at most four pairs give each total. The proof counts how often each product of weights occurs in one total. It eliminates some possibilities by comparing early totals. For the remaining cases it checks 51 sets of integer inequalities and [applies them to the actual pairs](DiceCrossing/CountRow.lean). This list is larger than the corresponding list in the paper because some restrictions are imposed later. No external computation is assumed. The intermediate table counts and individual auxiliary results are outside the comparison.

## The cubic example

Let a be the real root of a³ + a² + 3a = 1. Set b = 1 − a, u = (1 + a²)/2 and v = b²/2. For dice with normalized weights {1, a, u} and {1, b, v}, a uniform sum requires some total to have at least five representations. This proves the example in Sections 1.1 and 5.1. The example allows the labels of weights a and b to be absent. The unit weights and the two weights u and v must occur. See [Example](DiceCrossing/Example.lean).

- `DiceCrossing.local_identities` — The four expressions a + b, u + v + ab, u + ub + av and u + v + av + uv all equal one. Section 1.1, displayed identities.
- `DiceCrossing.five_representations` — For arbitrary finite integer supports with the indicated normalized weights, some attainable total has at least five distinct ordered label pairs if all attainable totals have equal weight. Section 5.1, cubic example of Theorem 2.

## Credits

See [sources and changes](PROVENANCE.md) for the earlier dice proofs and the finite checks.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build DiceCrossingSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.

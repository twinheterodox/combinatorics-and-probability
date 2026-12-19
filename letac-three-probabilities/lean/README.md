# Five representations for the cubic example in Letac’s dice problem

[Paper on Hexagon](https://hexagonmath.org/2612.03877v1) · [Statements](DiceCrossingChallenge.lean) · [Proofs](DiceCrossing.lean) · [Scope and credits](formalization.yaml)

Let a be the real root of a³ + a² + 3a = 1. Set b = 1 − a, u = (1 + a²)/2 and v = b²/2. For dice with normalized weights {1, a, u} and {1, b, v}, a uniform sum requires some total to have at least five representations. This proves the example in Sections 1.1 and 5.1.

## Verified results

- `DiceCrossing.local_identities` — The four expressions a + b, u + v + ab, u + ub + av and u + v + av + uv all equal one. Section 1.1, displayed identities.
- `DiceCrossing.five_representations` — For arbitrary finite integer supports with the indicated normalized weights, some attainable total has at least five distinct ordered label pairs if all attainable totals have equal weight. Section 5.1, cubic example of Theorem 2.

## Proof

The minimum total has just one representation. Comparing it with a pair of unit labels forces the common total weight to be one. Suppose every total has at most four representations. A total containing a pair of type (u, v) must contain both a pair of type (u, 1) and one of type (1, v). To see this, the proof bounds the root between 0.2955 and 0.2957 and assigns each product an integer within one of a thousand times its weight. The (u, v) code is 135. With zero padding for shorter rows, the other three codes must sum to between 861 and 869. Lean checks every triple and forces both codes 544 and 248.

Fix a second label s of weight v. For each first label i of weight u choose a pair (k, h) of weights (u, 1) with i + s = k + h. The map from i to k is injective. If two inputs had the same image, exchanging their second labels would give a total of weight at least 2u > 1. Finiteness makes the map surjective.

Now take the two forced pairs (k, l) and (r, s) of weights (u, 1) and (1, v) on the same total. Surjectivity supplies i and h with i + s = k + h. Then i + l = r + h has contributions u and 1. This is impossible.

## Scope

The example is proved as stated. The proof allows arbitrary gaps and multiplicities of each weight. It only requires the unit classes and the u and v classes to occur. The labels of weights a and b may even be absent. Uniformity is equality of sums of products on nonempty rows. Scaling each independent die by its largest probability preserves that equality. The proof derives the common weight and uses exact rational bounds, a kernel-checked finite test and a direct injection in place of the score calculation. There is no external certificate hypothesis. The general five-representation theorem, the cubic field theorem, the classification and elimination of the other tables and other weight systems are outside this formalization.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build DiceCrossingSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.

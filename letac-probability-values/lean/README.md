# If two unfair dice give equally likely sums, one die must assign at least three different probabilities to its numbers

[Hexagon 2612.00755v1](https://hexagonmath.org/2612.00755v1) · [Paper](../output/pdf/letac-probability-values.pdf) · [Challenge](LetacValuesChallenge.lean) · [Solution](LetacValuesSolution.lean)

**twinheterodox** · Lean 4.36.0 · Mathlib 4.36.0

For two independent dice with equally likely attainable sums, Lean proves that both dice are fair if each uses at most two distinct probabilities. There is no bound on the number of labels.

A die has a finite, nonempty set of integer labels and positive probabilities summing to one. The mass of a sum is the sum of the products of the two probabilities over its representations. Each weight is the probability divided by the probability at the least label, which is maximal under the uniform-sum hypothesis. A lighter label has weight below one. `Die.values` is the set of distinct lighter weights.

## Statements

| Paper | Declaration in `Letac` | Conclusion |
| --- | --- | --- |
| Theorem 1 | [two_probabilities](LetacValues/Two.lean) | At most two probabilities per die force both dice to be fair. |
| Section 2 | [algebraic_integer](LetacValues/Integral.lean) | Every normalized weight is an algebraic integer. |
| Theorem 2 | [one_exception](LetacValuesSolution.lean) | If the first die has just one lighter label of weight $a$ and algebraic degree $d$, the other has at least $\max(3,2d-2)$ different lighter weights. |
| Theorem 2 | [golden_ratio](LetacValues/Golden.lean) | With exactly three such weights, $a=(\sqrt{5}-1)/2$ and the three are $a,a^2,a^3$. |
| Theorem 3 | [two_representations](LetacValues/Thin.lean) | If a die is unfair and each sum has at most two representations, there are more differences than sums. Each die has at least two lighter weights. Two on one die force at least four on the other. |
| Proposition 6 | [minimum_weight](LetacValues/Least.lean) | With one lighter label of weight $a$, the least weight of the other die is below both $1/(2+a)$ and $\sqrt{2}-1$. |
| Proposition 7 | [thin_weights](LetacValues/ThinWeights.lean) | With two lighter weights and at most two representations per sum, the first and last lighter labels have equal weight. The proof gives the formula for the other weight and the bounds on the second die. |
| Lemma 4 | [directed_cycle](LetacValues/Cycle.lean) | In a set closed under two incoming steps, a predecessor at every position guarantees that every position lies on a directed cycle. |
| Lemma 5 | [predecessor_sums](LetacValues/Double.lean) | The two predecessor sums with complementary lighter weights force the golden ratio. |
| Section 5 | [triple_count](LetacValues/Exact.lean) | Suppose all attainable sums are equally likely and each sum comes from at most two ordered label pairs. Then each difference has at most three representations, and the number of distinct differences minus the number of distinct sums equals the number of differences with exactly three representations. |

Theorem 2 gives a necessary condition. [Corollary 2 of the subsequent paper](https://hexagonmath.org/2612.00827v1) ruled out the golden-ratio case. That stronger result is separate from the ten targets here.

## Proof

The [preceding dice project](../../letac-unfair-dice/lean/README.md) supplies the common-probability proof, endpoint identities and forced weights. Its [finite correlation argument](../../letac-unfair-dice/lean/Letac/Correlation.lean) proves the inequality used in Theorem 1.

For Theorem 2, a [coefficient recurrence](LetacValues/Recurrence.lean) constructs [distinct weights](LetacValues/Offsets.lean) of controlled polynomial degree. The [three-weight argument](LetacValues/Three.lean) and [quadratic coordinates](LetacValues/Basis.lean) give the classification directly. No trinomial-factor theorem is assumed.

For Theorem 3, a [difference triple](LetacValues/Triple.lean) and a [count of collisions](LetacValues/Difference.lean) give the strict inequality. The remaining exclusions use [complementary products](LetacValues/Partner.lean) and [polynomial identities](LetacValues/Complement.lean) checked by Lean.

## Build and verify

Keep both dice projects in their repository layout. From this directory run

```sh
lake exe cache get
lake build LetacValues LetacValuesSolution
sh compare.sh
```

The last command uses LeanExport and Comparator to compare all ten declarations in the [configuration](comparator.json) against independently stated targets. The Challenge alone has statement placeholders. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

[Apache License 2.0](LICENSE)

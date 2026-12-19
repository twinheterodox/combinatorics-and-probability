# Forced gaps and a count of lighter labels for symmetric unit sets

[Paper on Hexagon](https://hexagonmath.org/2612.03716v1) · [Statements](LightLabelChallenge.lean) · [Proofs](LightLabel.lean) · [Scope and credits](formalization.yaml)

For dice with one lighter label on the first die, a symmetric set of most likely labels on that die and a uniform sum, the end gaps between most likely labels are minimal. No consecutive gap occurs as a nonconsecutive difference. The number of lighter labels on the second die is at least its total normalized weight, with a stronger count for labels that receive help from several units.

## Verified results

- `LightLabel.chain` — For units x < y, the second weight at t + y − x equals a if x and y are consecutive and zero otherwise. Here t is the unique lighter position and a is its weight. Lemma 6, symmetric unit sets.
- `LightLabel.gap_bounds` — The first and last gaps are equal and minimal. A difference between nonconsecutive units cannot equal a consecutive gap. Lemma 6 and the spacing conclusions of Theorem 2, symmetric unit sets.
- `LightLabel.mass_bound` — Each positive second weight b(i) has at least one helper. If k(i) counts the units u with b(i + t − u) positive, then ∑ b(i) ≤ ∑ k(i)b(i) ≤ λ, where λ counts the second weights strictly between zero and one. Lemma 14, combinatorial inequalities.

## Proof

Normalize the largest weight on each die to one. Up to the lighter position, induction forces every earlier second weight to be zero or one. At t the weight must be 1 − a. At each later total t + y with y a unit, this leaves a to be supplied by earlier units. Once a gap has supplied a, the reflected total leaves no room for a further contribution from the same earlier unit. Induction in increasing order gives the consecutive pattern. A gap smaller than the first would require binary weights to complete a to one.

For the count, pair each positive second label i with every unit u that helps at i + t. The corresponding label j = i + t − u must be lighter. Regroup by j and reflect u to m − u. The weights charged to j all occur at the single total j + m − t and therefore sum to at most one.

## Scope

The statements are proved as stated for the symmetric class. The Dice structure spells out Section 2’s normalization. The least labels are zero, the second weight at zero is one, absent labels have weight zero and the convolution takes only the values zero and one. Unit positions on the first die are closed under reflection in the midpoint. This last condition explicitly restricts the scope to symmetric unit sets. All weights are real and supports are finite with arbitrary gaps. There is no degree or size threshold. Necessity of symmetry (Lemma 5), algebraic degree and norm estimates, exclusion of progressions and end gaps, the numerical bounds of 303 labels, 301 lighter labels and eleven probabilities, and the examples are outside this formalization.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build LightLabelSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.

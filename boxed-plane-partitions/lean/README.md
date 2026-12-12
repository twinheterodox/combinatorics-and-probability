# Boxes with cyclic tiling groups have one layer or size 2 × 2 × 4

[twinheterodox, Hexagon 2611.00730v1](https://hexagonmath.org/2611.00730v1) · [Illustrated paper](../output/pdf/boxed-plane-partitions.pdf) · [Statements](TilingBoxesChallenge.lean) · [Proofs](TilingBoxes.lean)

A box with dimensions $1,3,3$ has twenty stacks, as does the cube with side two. Their tiling groups require one and two generators respectively. The Lean project proves the classification and gives the generator count for every box.

| Reference | Result | Declaration in TilingBoxes |
| --- | --- | --- |
| Theorem 1 | A positive box has cyclic group exactly when one side is one or its sides are a permutation of $2,2,4$. | [cyclic_classification](TilingBoxes/Exceptional.lean) |
| Theorem 1 | The exceptional group is isomorphic to $\mathbb Z/105\mathbb Z$. | [exceptional_iso](TilingBoxes/Exceptional.lean) |
| Theorem 2 | A tuple of $n$ generators exists exactly when every prime-power multiplicity is at most $n$. | [minimum_generators](TilingBoxes/Minimum.lean) |
| Theorem 6, first assertion | The dimension of the dual over the field with $p$ elements is the maximum multiplicity at powers of $p$. | [rank_iff](TilingBoxes/Dual.lean) |
| Section 7 | The product of cyclotomic factors with these exponents satisfies MacMahon’s product identity after clearing denominators. | [macmahon](TilingBoxes/Volume.lean) |

## Presentation and proof

The [presentation](TilingBoxes/Presentation.lean) sorts the sides and uses the ordinary Carlitz matrix of Section 3. In row $i$ and column $j$ the entry is the coefficient of $X^{b+j}$ in $(X-1)^{b+c}X^i$. This inserts the sign $(-1)^{c+i-j}$ into the binomial coefficients. Changing row and column signs preserves the presented group. In this basis the exceptional isomorphism sends $(x,y)$ to $9x+5y$ modulo 105.

The [polynomial decomposition](TilingBoxes/Split.lean) expresses the dual rank problem in terms of two polynomials with disjoint supports. A [Wronskian argument](TilingBoxes/Wronskian.lean) and [Frobenius descent](TilingBoxes/Obstruction.lean) give one direction of the rank criterion. [Lifting](TilingBoxes/Lift.lean) and [dimension bounds](TilingBoxes/Dimension.lean) give the converse. The proof then [combines the separate primes](TilingBoxes/Generators.lean). The [residue formula](TilingBoxes/Levels.lean) is related to the factorial product by [floor sums](TilingBoxes/Floors.lean).

The cyclicity proof uses [binomial carries for two layers](TilingBoxes/Two.lean) and compares [an upper bound](TilingBoxes/Upper.lean) with [growth of an interior product](TilingBoxes/Growth.lean) for larger boxes.

The formalization starts from the Carlitz presentation. The identification with the triangle matrix, the interpretation of MacMahon’s product as a stack enumerator, the weighted Smith form of Theorem 3 and the primary decomposition in Theorem 6 are outside its scope.

## Verification

With Lean and Mathlib 4.36.0, run the following from this directory.

~~~sh
lake exe cache get
lake build TilingBoxesSolution
sh compare.sh
~~~

[Comparator configuration](comparator.json) · [Verification script](compare.sh) · [Formalization metadata](formalization.yaml) · [Apache License 2.0](LICENSE)

Only the [Challenge](TilingBoxesChallenge.lean) uses placeholders. The [Solution](TilingBoxesSolution.lean) proves all five targets with the three permitted axioms of Lean.

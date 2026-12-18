# Exact checks for *One lighter label in Letac’s dice problem*

Run `python3 checks/verify.py` from the directory containing `checks/`. Use Python 3.10 or newer with assertions enabled. Only the standard library is needed. The runner starts each program separately, compares its output with [expected.txt](expected.txt) and reports success only if every assertion and the transcript comparison pass.

## What is checked

- [check.py](check.py) uses Lagrange interpolation at distinct integer nodes to recover the first coordinate polynomial. It tests 3,696 formal factorizations, including some with several marked positions, and 12,261 symmetric sets of unit positions with largest label at most 24. It also enumerates short binary products by exact rational division. The checks with prescribed symmetric functions test coefficient identities on these prefixes.
- [check_coordinates.py](check_coordinates.py) compares division and basis conversion in a degree-five quotient ring with reversal of an integer polynomial. The two orientations of 1,200 inputs give 54,258 coefficient identities. It checks the sums over translated unit sets, the two-coordinate formulas and the sign argument. The rational sign tests use denominators 17, 31 and 61 with the displayed integer-coordinate ranges in the code.
- [check_progression.py](check_progression.py) tests both readings of the first differing coefficient and the cancellation for arithmetic progressions on 10,520 synthetic inputs. There are 2,104 additional checks at order four. An independent sweep of the six endpoint bits for orders 4 through 10 and multipliers ±1, ±2, ±3 gives 2,688 choices. Just one equality survives before the final weight test.
- [check_end_gap.py](check_end_gap.py) tests 2,322 nonnegative prefixes and 143,776 initial quotient comparisons. It separately tests the counting inequalities for 448,560 choices of gaps, lighter position and order. These include patterned symmetric inner gaps of lengths 1 through 13, a first gap from 2 through 16 and orders parameterized by h from 3 through 16.
- [check_values.py](check_values.py) tests the three leading coefficients for 57,330 choices, the short configuration on 51,033 prefixes, and all 256 independent assignments of the eight bits in the four-unit degree-five estimate. It checks the two remaining coefficient pairs, the factorization excluding one pair, and the root bounds and norm value for the other. For Section 7.3 it varies the free digits through the offset used in the comparison, with 1 ≤ r ≤ 4 and r < s ≤ 4r. The tests cover 6,298 instances with a missing unit and 2,394 with both units present, including 184 comparisons that need a quadratic coefficient to distinguish two cubics. It multiplies the example with units 0, 9, 20, 29 symbolically through degree 39, including the optional term at 38 and the excess at 39. For each weight it substitutes a = z/(2+2z) and checks that clearing the fourth power of the denominator gives nonnegative coefficients. This covers 0 ≤ a < 1/2, with a = 1/2 by continuity.

## Counting by weight in Section 8

- **Reflection.** [check_mass.py](check_mass.py) retains every eligible pair of an index and a unit. In 52,666 groups, including 33,028 with more than one index, the assigned weights sum to at most one at the reflected total. These tests use weights in quarters and impose only the capacity constraint on unit contributions. The proof that every index has a helper uses uniformity.
- **Four-unit quintic.** [check_values.py](check_values.py) tests 1,968 local products through degree 2y + 2r, where y is the distance from the chosen end. The program checks that each of three consecutive totals spaced r apart receives contributions from at least two units. The rational sample weights 8/15, 4/7 and 7/12 lie in the quintic root interval. These are tests of local constraints only.
- **Coefficient identity.** In 546 tests of (31), [check_mass.py](check_mass.py) divides by the full norm and multiplies by its reversal. It constructs the other side by separate multiplications and divisions by the unit polynomials. These inputs can have nonbinary reversed products.
- **Coefficient bounds.** The same program makes 7,637 local tests of Lemma 15, prescribing compatible binary prefixes for the two products and freely varying later bits. It checks the five possible pairs under the relaxed binary conditions and tests the coupled differences at 18,491 indices, including negative indices.
- **Degree cutoff.** The program compares two exact computations of the recurrence through index 52. One uses rational numbers and a running sum. The other rescales each term to the integer 85 · 4ʲ Rⱼ / 64 and sums the preceding terms directly. It verifies the fractions for T₈ and T₅₁, the negative sign of T₅₂, and the choice between the two alternatives at each step. There are 2,679 comparisons with the bounds for individual unit counts q from 4 to 60 and degrees 5 to 51.

## Counting positions in Section 9

[check_positions.py](check_positions.py) checks the initial quotient through degree r for every free binary prefix with 1 ≤ r ≤ 9 and d in {5, 6, 51, 52, 53, 70}. These 3,066 tests verify the negative coefficient at r and the binary coefficients below r. Successive division by U gives 2,244 further tests of the coefficient at offset 2r for orders 2 through 69.

The geometry check uses 54,288 tuples (r, t, s, d). It takes 1 ≤ r ≤ 13, r < t ≤ 6r, t < s ≤ 7r and d in {52, 53, 54, 60}, excluding t = 2r and s = 2r. At the least allowed separation the two lists intersect only at their farthest positions, giving 6d − 11 distinct internal labels. Increasing the separation by one already makes the lists disjoint. This test allows configurations that may fail other necessary conditions on the dice.

## Scope

A prefix enforces the selected equations only through a stated degree. A synthetic input imposes particular coefficient identities without imposing every condition on a pair of dice. Its reversed product can have coefficients outside {0, 1}. The seeded random tests check polynomial identities only. None of the finite tests establishes the general theorems or checks the external trinomial theorem.

## License

The project-owned verification material is distributed under the Apache License, Version 2.0. The full license is in `checks/LICENSE` in the source tree and `LICENSE` at the root of the archive.

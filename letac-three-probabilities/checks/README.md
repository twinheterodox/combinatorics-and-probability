# Exact checks for Three probability values in Letac’s dice problem

Run from the paper directory or from the root of the extracted verification archive.

```sh
python3 checks/run.py
```

Use Python 3.10 or later with SymPy and with assertions enabled. The recorded run used Python 3.14.4 and SymPy 1.14.0. No network connection, optimization software or manuscript files are needed. The runner stops on a failed check and compares the printed results with [expected.txt](expected.txt). To repeat one calculation, run its script directly with the same Python interpreter.

## Calculations used in the proofs

| Location | Program | Calculation |
| --- | --- | --- |
| §3.4 | [check_five.py](check_five.py) | Solve the first equations, form all 972 pairs of remaining polynomials and factor their common divisors over the rationals. |
| §3.4 | [check_by_interpolation.py](check_by_interpolation.py) | A separate integer computation uses determinants and interpolation. After removing linear and quadratic factors, only two cubics remain. Both have discriminant 592. |
| §3.5 | [check_late.py](check_late.py) | Test the 12 further equations for the corollary and use rational bounds for the last three choices. |
| §§4–5 | [verify.py](verify.py) | Generate all cubic tables with [candidates.py](candidates.py), filter their necessary rows with [prefix.py](prefix.py) and verify the [integer certificates](certificates.json). |
| §§4–5 | [replay.py](replay.py) | Reconstruct the equations by interpolation, solve linear systems for weights and use field norms to test signs. Compare tables, cases and rows with the first computation. Apply the same certificates with direct quadratic evaluation and a weaker list of necessary rows. |

The two implementations were written in the same investigation. They check the finite calculations. The arguments that reduce arbitrary finite supports to those calculations are in the paper.

## Reading the certificates

There are 518 distinct tables. Of these, 404 lack an essential cell and 77 more fail the initial row tests. Each of the 37 remaining tables has one or two inequalities. All 41 inequalities are checked with integer arithmetic.

Each key of `certificates.json` encodes `[[T,L,N],d,[u0,u1,u2],[v0,v1,v2]]`. The number `a` is the unique real root of `X³ − TX² + LX − N`. Divide each of the last two triples by `d` to obtain the coordinates of `u` and `v` in the basis `1,a,a²`. Each value is a list of steps `[h,c]` in order of application.

* The first nine coordinates of `c` refer to the cells of the table in row order, with first-die weights `1,a,u` and second-die weights `1,b,v`. The remaining 45 refer to pairs of cells `(i,j)` in lexicographic order, `0 ≤ i ≤ j ≤ 8`. Crossing exchanges the second-die classes for the pair counts on differences.
* The threshold `h` is one or two. The increment and pair checks of §5.2 extend the inequality to all multiplicities on differences. Only the sum rows have a bound of four.
* A positive score excludes a sum row. After each step the program checks the surviving rows again. The unit row is required by the smallest total.

The optional search mode of `verify.py` uses NumPy and SciPy to find inequalities. It overwrites the certificate file, so use a separate copy for experiments. The ordinary verification run only reads the file.

## Further checks and examples

* [check_patterns.py](check_patterns.py) considers the 465,751 ordered disjoint triples on indices 0 to 10 in which the first indicator contains zero and the other two are nonempty and ordered by first occurrence. It tests the possible quadratic relation. Seven dependent triples also have the largest occupied index in the first class. These satisfy the endpoint condition in Appendix A.
* [check_series.py](check_series.py) checks the 48 local cases that admit an integral deviation in Lemma 6 and 1,360 seeded tests of the last block identity in Lemma 7.
* [check_example.py](check_example.py) reconstructs both examples. For §§1.1 and 5.1, six of 494 nonempty multisets of up to four nonunit cells give weight one. The script checks their scores, the three crossed pairs and the score of −1 for the five-term row. For §4.4 it reconstructs all 14 nonunit rows of the other table, verifies the two conditions for merging classes and checks why case I fails at twice the first lighter label.

## License

The project-owned programs, certificates and reference output are covered by the Apache License, Version 2.0. The full license is in `checks/LICENSE` in the paper directory and `LICENSE` in the extracted archive. Third-party software retains its own terms.

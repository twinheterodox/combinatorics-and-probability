# One lighter label in Letac’s dice problem

twinheterodox<br>
Prepared with Codex

[Read the paper](output/pdf/letac-one-lighter-label.pdf) · [LaTeX source](paper/letac-one-lighter-label.tex) · [Verification archive](output/pdf/letac-one-lighter-label-checks-v1.zip)

Suppose the labels 0, 10, 20, …, 1000 are equally likely on one die and 37 is a little less likely. Can any independent second die make every attainable total equally likely?

**No.** The same answer holds for an arithmetic progression of any length and step, with the lighter label anywhere outside the set of most likely labels. The second die can have any finite set of integer labels and any probabilities. The number of ways of making a total is unrestricted.

## What if the spacing is irregular?

For a die with one lighter label to have a partner giving uniform sums, the following conditions are necessary.

- The most likely labels are symmetric, and their two end gaps are minimal. A gap between consecutive ones cannot be the distance between two nonconsecutive ones.
- At least two most likely labels lie on each side of the lighter label.
- The ratio of the lighter probability to the maximum is an algebraic integer of degree at least five. Theorem 2 specifies the first three coefficients after the leading term of its minimal polynomial.
- The other die needs **at least 303 labels**. At least 301 have probability below its maximum, with at least eleven distinct probabilities among them.

The general one-lighter-label case with irregular spacings remains open here. Section 10 gives a concrete warning about testing only the first few totals. One choice of weights works through total 38 and exceeds the required weight at 39.

## Why 303 labels?

The degree of the lighter weight determines which count works best.

- **Degrees 5–51.** Each label on the second die needs help to complete the total it makes with the lighter label. Section 8 counts every label that helps. Reflection shows that the weights assigned to each helper sum to at most one. The total weight of the second die alone forces more than 300 lighter labels, except in one case. In that case, three labels at each end need at least two helpers apiece. Counting these extra contributions gives the same bound.
- **Degrees 52 and higher.** Section 9 locates 3d − 5 lighter labels from each end of the second die. Only the two farthest positions can coincide. This gives at least 6d − 11 labels below the maximum, already 301 at degree 52.

The two extreme labels have maximum probability, bringing the total to at least 303. Section 7 separately counts the distinct probabilities. The [review record](review/README.md) describes the auditor’s contributions to the proof and independent reproduction of all 41 numerical checks.

## Lean

[Verified statements and proof sources](https://github.com/twinheterodox/combinatorics-and-probability/blob/7520f4de1644b031ab164fe6f3b81a6daf8699f5/letac-one-lighter-label/lean/README.md) · [Current project](lean/README.md)

With one lighter label, Lean rules out every arithmetic progression of most likely labels. For a uniform sum it proves symmetry, spacing, the degree and leading coefficients of the minimal polynomial, and at least two most likely labels on each side. The partner needs at least 303 labels, including 301 lighter labels carrying at least eleven distinct probabilities. The illustrative examples are outside this selection.

## Reproduce the draft

From this directory run

```sh
python3 checks/verify.py
python3 tools/build_paper.py
```

The checks require Python 3.10 or later and use only the standard library. The build requires pdfLaTeX with the packages named in the main source and Poppler’s `pdfinfo`. The checked-in vector diagram is already included. To regenerate it separately, run `python3 tools/draw_gaps.py` with ReportLab, Fontconfig and Liberation Serif installed.

The build writes the PDF and verification ZIP under [output/pdf](output/pdf/) and records the inputs and results in [build-record.json](paper/build-record.json).

[Check descriptions](checks/README.md) · [Sources and reading scope](sources/README.md) · [Review scope](review/README.md)

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE). The verification archive contains a copy of the license. Cited works retain their own terms.

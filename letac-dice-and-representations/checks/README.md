# Verification of the finite dice theorem

From the paper directory, or the directory where you extracted
letac-dice-checks-v1.zip, use Python 3 with SymPy (tested with 1.14.0).

```sh
python3 -B checks/verify.py
```

[`row_alphabets.py`](row_alphabets.py) generates the 106 ordered symbolic possibilities and
159 distinct admissible real weight tables. Requiring every product type
leaves 75. The necessary row at twice the first fractional index leaves
66. The wrapper regenerates [`three-representations.json`](three-representations.json) in a temporary
directory and compares it with the complete distributed result.

[`crossing_certificate.py`](crossing_certificate.py) verifies the 66 integer separation certificates
in [`crossing-duals.json`](crossing-duals.json) for rows of at most three representations. It
checks the inequalities for arbitrarily large difference multiplicities.
The optional search for new separators uses SciPy. Checking these
distributed separators requires only integer and rational arithmetic.

[`cubic_check.py`](cubic_check.py) independently enumerates the same tables and rows.
[`full_rows.py`](full_rows.py) and [`unrestricted_check.py`](unrestricted_check.py) enumerate rows without a length
bound for the specified tables. They verify 123 exclusions among the
159 tables originally found with the short-row hypothesis. There are
33 missing cell types, 10 missing initial rows and 80 integer crossing
certificates in [`unrestricted-duals.json`](unrestricted-duals.json). The other 36 tables, and tables
outside this list, are not resolved by that unrestricted check.

[`independent_crossings.py`](independent_crossings.py) reconstructs the finite lists from integer
polynomials and checks the integer inequalities on all allowed regions
of difference multiplicities. It reads the JSON data and imports no
other project program. For the cases covered by Long under weaker
hypotheses it tests the 83 witnesses in [`additional-crossings.json`](additional-crossings.json).
There are nine three-weight cubic tables. The 75 four-weight quartic
tables use 74 certificates because two real embeddings have the same
row equations. Together these 83 checks cover 1,460 difference
regions, including 101 with unbounded multiplicities. The check also
verifies the examples at 41 and 42 and the ten least exponents of the
products of pairs of class polynomials.

The proofs from the two-roll identity and the polynomial products of
classes are in the manuscript and require no numerical enumeration.

The project-owned programs, documentation and certificate data are
distributed under the Apache License, Version 2.0. The full license
is in [`LICENSE`](LICENSE) in the extracted archive.

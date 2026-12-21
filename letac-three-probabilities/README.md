# Three probability values in Letac’s dice problem

**twinheterodox**  
Prepared with Codex

[Read the paper](output/pdf/letac-three-probabilities.pdf) · [Verification ZIP](output/pdf/letac-three-probabilities-checks-v1.zip) · [LaTeX source](paper/letac-three-probabilities.tex)

Letac asked whether two independent dice must both be fair if every attainable sum has the same probability. Suppose each die has at most three distinct positive probabilities. Either die may have arbitrarily many integer labels, and the labels may have gaps.

* **Theorem 1.** In a counterexample, each die would use exactly three probabilities. The probabilities on each die would form a rational basis of the same cubic field with exactly one real embedding. This holds however many pairs give a sum.
* **Theorem 2.** A counterexample would have to make some sum in at least five ways. Consequently, if every total occurs at most four ways, both dice are fair and each attainable sum occurs just once.

The unrestricted three-against-three case remains open in this work.

## How to read the paper

The example in §1.1 gives two triples of weights that appear to work. Every kind of pair can occur in a combination of weight one. Section 4 derives the triples from the first few totals, and §5 shows why no assignment of labels can realize them under the four-representation bound. Two ways to make a sum also force two ways to make a difference. Counting those pairs eliminates the example.

Sections 2 and 3 prove the field result. Corollary 8 explains why labels between multiples of the first less likely label must play a role. Sections 4 and 5 reduce the bounded problem to 518 weight tables and exclude all of them.

## Lean

[Verified statements and proof sources](https://github.com/twinheterodox/combinatorics-and-probability/blob/eb8a660e56dc5b308f9162d92927cbfe951e49ab/letac-three-probabilities/lean/README.md) · [Current project](lean/README.md)

For two finite integer dice with at most three probability values each, suppose the sum is uniform on attainable totals. If either die is unfair, the probabilities on each die form a basis of the same cubic field with one real embedding, and some total has at least five representations. If all totals have at most four representations, both dice are fair and every attainable total is unique. The intermediate table counts and individual auxiliary results are outside the comparison.

## Reproduction

From this directory, run the following commands with assertions enabled.

```sh
python3 checks/run.py
python3 tools/build_paper.py
```

The [verification guide](checks/README.md) describes the Python and SymPy requirements, the [reference transcript](checks/expected.txt) and the [integer inequalities](checks/certificates.json). The verification ZIP works on its own. The proof places no multiplicity limit on differences.

The build uses Python 3, pdfLaTeX with the packages listed in the [main source](paper/letac-three-probabilities.tex), and Poppler’s `pdfinfo`. It produces the PDF and the verification ZIP in `output/pdf/` and records the result in [build-record.json](paper/build-record.json). The [vector illustration](paper/crossing.pdf) is included. To regenerate it, run `python3 tools/draw_crossing.py` with ReportLab 5.1.3.

[Sources and reading scope](sources/README.md) · [Review status](review/README.md)

## License

Project-owned material in this directory is distributed under the [Apache License, Version 2.0](../LICENSE). External works and software retain their own terms.

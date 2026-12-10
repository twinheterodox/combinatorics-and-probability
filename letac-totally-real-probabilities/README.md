# Letac's dice conjecture holds if either die has totally real probabilities

- [Reader PDF](output/pdf/letac-totally-real-probabilities.pdf)
- [LaTeX source](paper/letac-totally-real-probabilities.tex)

If two independent dice with finite integer supports give each attainable
sum the same probability and the positive probabilities on either die
are totally real, both dice must be fair. The paper rules out the
golden-ratio weights left open in Theorem 2 of [Hexagon 2612.00755v1](https://hexagonmath.org/2612.00755v1).

A counterexample would have strictly more distinct label differences
than sums. A second application proves fairness with arbitrary
probabilities if, for each difference, the first labels of the pairs
giving that difference form an arithmetic progression.

Run make in this directory to build the PDF with pdfLaTeX, Latin Modern,
microtype, the AMS packages, geometry, xcolor and hyperref. Run make check
to verify the weighted counting identity and the progression inequality
on all ordered pairs of subsets of {0,...,6} containing 0. This uses
only the Python 3 standard library. To reproduce the larger enumeration
reported in the independent audit, run python3 [`checks/verify.py`](checks/verify.py) --max-label 8.
Of 65,536 pairs, 17,435 meet the progression hypothesis and 3,274 of
these satisfy the strict inequality. The manuscript gives the general proofs.

The subject repository's [`LICENSE`](../LICENSE) covers project-owned material under
the Apache License, Version 2.0.

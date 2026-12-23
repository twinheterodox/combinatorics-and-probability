# Any counterexample to Letac's dice conjecture has at least eight labels of submaximal probability

twinheterodox
Prepared with Codex

Roll two independent dice whose labels are arbitrary finite sets of integers.
If all attainable sums are equally likely, any counterexample to Letac's
conjecture needs at least eight labels that are less likely than the most
likely label on their own die. The count is across both dice. If one die has
just one such label, the other needs at least eight of its own.

In particular, for supports of five and six labels, fair dice give uniform
sums exactly when all thirty pairs have different totals. If any two pairs
collide, no positive assignment of probabilities can make the sums uniform.

## Read the current paper

<https://github.com/twinheterodox/combinatorics-and-probability/blob/main/letac-unfair-dice/output/pdf/letac-unfair-dice.pdf>

## Lean formalization

[Hexagon 2612.00708v1](https://hexagonmath.org/2612.00708v1) · [Pinned Lean proof](https://github.com/twinheterodox/combinatorics-and-probability/blob/e3f8a61f6e0ee4ab7889642beab45d9b01e09b44/letac-unfair-dice/lean/README.md) · [Thirteen statements](lean/LetacChallenge.lean)

Lean proves both lighter-label bounds, the support criterion with uniqueness and the [coefficient-field results](lean/README.md#coefficient-fields). It checks the finite certificates and derives the relative and absolute degree bounds directly from the convolution.

## Download the verification archive used in Section 5

<https://github.com/twinheterodox/combinatorics-and-probability/releases/download/letac-v1.0.0/letac-proofs-v1.zip>

## Build from the editable LaTeX source

```sh
make
```

Run make in this directory with Python 3, pdfLaTeX and the packages listed in
[`paper/letac-unfair-dice.tex`](paper/letac-unfair-dice.tex). The sources for individual sections are in
[`paper/`](paper). The appendix gives the coefficient-field results and a second
argument describing necessary overlaps when the counts are two and four.

## Verify the computational proofs

```sh
python3 checks/verify.py --jar /path/to/smtinterpol.jar
```

Run this command in the same directory. For dependencies, expected counts
and the optional second proof of the two-and-five exclusion, see
[`checks/README.md`](checks/README.md). Sources and historical scope are in [`sources/reading.txt`](sources/reading.txt).
The mathematical and computational review record is in [`review/scope.txt`](review/scope.txt).

The build places letac-proofs-v1.zip beside the PDF in [`output/pdf/`](output/pdf).
Section 5 of the PDF links directly to the same archive on GitHub.

## License

Project-owned material in this repository, including the corresponding files
in earlier public versions and downloads, is available under the Apache
License, Version 2.0. The full text is in [`LICENSE`](LICENSE). Third-party material
retains its own terms. Existing license grants continue to apply.
The license covers the verification programs, data and certificates in
letac-proofs-v1.zip.

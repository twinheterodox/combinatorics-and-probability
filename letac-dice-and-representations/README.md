# When unfair dice need at least four ways to make one sum

twinheterodox
Prepared with Codex

If two independent integer-valued dice give equally likely attainable
sums and use at most two and four distinct positive probabilities,
respectively, then either both are fair or one total has at least four
representations. The number and spacing of the labels are unrestricted.

A separate result concerns two rolls of the same die. If x is a most
likely label and y a less likely label, uniqueness of both x+y and 2y
as unordered pairs excludes every partner whose probabilities have
rational span of dimension at most two. The class-product theorem
gives a test using only which labels have equal probabilities.

Read [`output/pdf/letac-dice-and-representations.pdf`](output/pdf/letac-dice-and-representations.pdf).
The editable source is [`paper/letac-dice-and-representations.tex`](paper/letac-dice-and-representations.tex).
The reference and source-reading records are in [`sources/`](sources).

From this directory, run

```sh
python3 -B tools/build_paper.py
python3 -B checks/verify.py
```

The PDF build uses pdfLaTeX and pdfinfo. It also creates the companion
archive [`output/pdf/letac-dice-checks-v1.zip`](output/pdf/letac-dice-checks-v1.zip) with all verification files
and the full Apache License 2.0. Extract it and run the same verification
command from the directory containing [`checks/`](checks). The finite verification
uses Python 3 and SymPy. See [`checks/README.md`](checks/README.md) for the scope, including
the 83 additional certificates for the cubic and quartic cases.

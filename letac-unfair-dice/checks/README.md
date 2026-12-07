# Reproducing the unfair-dice computations

A split `r-s` counts the positive-probability labels below the maximum on the first and second die, respectively. The computations exclude `2-4`, `3-3`, `1-6`, `2-5` and `3-4` in the proof of the eight-label lower bound. The additional `1-7` calculation shows that if one die has just one lighter label in a counterexample, the other must have at least eight. All checks allow arbitrary integer labels and arbitrarily many labels of maximum probability.

## Run the verification

Use Python 3.10 or later in an environment with pip, and a Java runtime on your path. Run these commands from the **project root**, the directory containing `checks/`. The two algebraic enumerations use python-flint. The four position arguments use the standalone proof checker in the indicated SMTInterpol release.

```sh
python3 -m pip install python-flint==0.9.0
curl --fail --location --output smtinterpol.jar \
  https://repo.maven.apache.org/maven2/de/uni-freiburg/informatik/ultimate/smtinterpol/2.5-1388-ga5a4ab0c/smtinterpol-2.5-1388-ga5a4ab0c.jar
python3 checks/verify.py --jar smtinterpol.jar
```

After the dependencies are installed, verification runs offline. The driver regenerates the statements in a temporary directory, checks every proof against its statement, and reports any mismatch. A successful default run finishes with all six splits and **625 archived proofs checked**. To retain the regenerated SMT-LIB files for inspection, add `--output` followed by a directory name. To run individual splits, pass `--case` once per split. The one-label cases can run with Python and python-flint alone. The four archived cases need Python and Java.

## What the checks establish

For each of the following splits, the geometry statements certify that the listed cases cover every possible position of the lighter labels. A mass statement asks whether fractional weights and choices of unit positions can satisfy the convolution equations for one such case. A contradiction rules out a genuine pair of dice in that case. The manuscript derives these necessary conditions from uniformity of the sum.

| Split | Geometry proofs | Mass proofs | Total |
| --- | ---: | ---: | ---: |
| `2-4` | 1 | 109 | 110 |
| `3-3` | 1 | 62 | 63 |
| `2-5` | 42 | 41 | 83 |
| `3-4` | 1 | 368 | 369 |
| **Total** | **45** | **580** | **625** |

The `2-5` proof groups the five fractional labels on the second die into chains whose successive terms differ by the distance between the two fractional labels of the first die. One geometry proof covers all 41 patterns. The other 41 verify the position comparisons used within each pattern. Each pattern yields one contradictory mass system, including the pattern with no such gaps.

The single-label computations run in exact rational polynomial arithmetic. They enumerate which interior labels can occur in each row and apply the endpoint and subset conditions from Yi Yu's work. [Yu, *Green’s Problem 28: The (1,5) Case and Restrictions on Fractional Coefficients*](https://doi.org/10.5281/zenodo.24767613)

| Split | Enumeration | Decisive check |
| --- | --- | --- |
| `1-6` | 2,401 labelled matrices. The endpoint equation leaves 4,966 matrix and irreducible-factor pairs. | All 348 pairs satisfying the sum-one subset condition force an interior weight to be 1. No consistent singular case remains. |
| `1-7` | 6,874 classes account for all 759,375 labelled matrices. The four singular systems give 2, 3, 5 and 9 assignments with irrational interior weights. | The 115 nonsingular and 19 singular assignments with irrational interiors give 185 endpoint choices. Every choice fails the shared-source condition. Discarding only interiors equal to 1 leaves 218 endpoint choices, all of which also fail. |

The shared-source condition applies when the lower endpoint equation and an interior row use the same label on the second die. Some subset of that die's fractional labels must then contain both the lower endpoint and the interior label for that row and have total weight 1.

## Optional second proof for the two-and-five split

```sh
python3 checks/verify.py --case 2-5-large --jar smtinterpol.jar --jobs 4
```

This runs a separate positional proof of the same exclusion. It regenerates a global coverage statement and 1,306 mass systems from `covers/cover-25.json`. SMTInterpol solves the statements afresh and checks its proofs internally. Each worker uses a Java heap of up to 1 GiB. The default is one worker. The 1,307 statements in this optional run are additional to the 625 archived proofs.

## Files

- `covers/` contains the four positional certificates. Each lists linear equations for a region and the convolution totals to test.
- `proofs/` contains the eight compressed SMTInterpol proof files, one geometry file and one mass file for each archived split. The checker reads them directly.
- `positions_six.py` and `positions_seven.py` reconstruct the statements for the positional covers. `five_label_gaps.py` and `gap_certificate.py` construct the shorter two-and-five proof.
- `one_six.py` and `one_seven.py` perform the two graph enumerations, factor the endpoint polynomials, locate roots by Sturm's theorem, and check the candidate weights.

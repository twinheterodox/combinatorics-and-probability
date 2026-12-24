# Finite checks for *How much space does it take to hide the arrow of time?*

Run the following command from the extracted archive root or from the paper directory in the repository. It needs Python 3.10 or later, with no additional packages.

~~~sh
python3 checks/check.py
~~~

Compare the output with [expected-output.txt](expected-output.txt). A failed check raises an exception. All decisions and likelihood comparisons use integers or exact fractions. Only the displayed percentages are rounded.

## Coverage

- **Section 4, 28 lights.** Generate the 128 clean words per label in one 14-bit layer. Test all 16,384 coordinate subsets for the witness property. Check a specific six-site test and sum the likelihoods of all two-layer increments by grouping equal likelihood pairs. The exact error fraction is for the optimal decision on two complete frames.
- **Section 3.2, four lights.** Take two layers of the form $(u,u+b)$ with independent fair $u$ in each layer. Verify stationarity and asymmetry of the full two-frame law. Sum all three-frame paths for all 64 one-site schedules and eight answer strings, in both orders. Each branch of an adaptive strategy corresponds to such a schedule and answer string.
- **Section 7, unequal widths.** Take three rows $x+b$, $x+y$, $y$ of widths 3, 2 and 1. Enumerate the clean words and all 512 patterns of flips on the resulting nine observations. The short checks are linear, so subtracting the clean word reduces nearest correction to finding the allowed residuals closest to the flip pattern. Test every tie. Check the half-error bound component by component, the change of assignments, and the required component size and location for each remaining bad row.
- **Sections 5–6, tree parameters.** Test every choice of multipliers at every height from 1 through 12. Check the scale ratios, width bounds, field sizes and input capacities.
- **Section 10.1, 33 lights.** Check all 131,072 inputs to a binary matrix. The minimum distance is five. Test every nonempty set of at most five sites. Exactly three cancel the 16 private bits, all of size five. One reads the encoded bit and two have even parity for both values. Check the two sets displayed in the paper, numbering the lights from 1 at the least significant bit. Verify the numerical inequalities for the volume and noise estimates, and evaluate the union bound for every tile size from 17 through 256.
- **Section 10.2, fitting the tiles.** Test 1,656 narrow and 35,208 wide rectangle cases. For each wide case try every integer scale in the indicated interval, giving 140,694 scale checks. The small illustrative constants test the rounding inequalities. They do not estimate the constants in the layout or the size at which the theorem applies.
- **Section 11, private seeds.** Use the first 16 columns of the matrix from Section 10.1. Check all 65,535 nonzero combinations to see that each involves at least five of the 33 sources. With 16 responses, guess forward for fewer than four disagreements. Compute the success probability from the binomial laws with parameters $1/100$ and $1/2$, giving the playback orders equal prior probability. This is the performance of the specified test. The program also verifies the two exponential bounds have bases below one.

These finite calculations illustrate the argument. They do not check the infinite family of geometric layouts or prove the asymptotic bounds. The paper supplies those proofs.

## License

The verification program, transcript and this guide are distributed under Apache License 2.0. The full license is at the root of the archive and at the root of the repository.

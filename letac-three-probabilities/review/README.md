# Review scope

## Independent audit of the 16-page draft

On December 17, 2026 an independent AI auditor reviewed the mathematical arguments and exposition of both theorems, Corollary 8 and Appendix A. The review covered the formal series argument, all five orders of first occurrence, the use of the cited results and the treatment of differences of unbounded multiplicity. The auditor found no substantive error or gap.

The auditor wrote separate arithmetic code and used the integer certificates as data. The independent calculation reproduced all 972 polynomial pairs, the 16 distinct irreducible factors, the 518 cubic tables and their rows. It excluded 404 tables for missing cells and 77 by the initial conditions, then verified all 41 inequalities for the remaining 37 tables. It left no survivors. The auditor also reproduced the original PDF and verification archive byte for byte.

This was a review of the paper and its computations. It did not establish priority or formally verify the proofs.

## Checks on the 17-page revision

The theorem statements and bounds are unchanged. The added examples in §§4.4 and 5.1 were checked during the independent audit and then reproduced in [the example checker](../checks/check_example.py). The second example demonstrates why a particular score fails at five representations. The unrestricted three-against-three problem remains open in this work.

The revised manuscript received local checks. A clean build reproduced the PDF and verification archive byte for byte. All 15 archive entries matched their sources and a clean extraction reproduced the [full transcript](../checks/expected.txt). All 17 pages were inspected and all 91 internal links resolved.

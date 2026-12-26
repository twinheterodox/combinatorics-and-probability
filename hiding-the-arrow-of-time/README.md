# How much space does it take to hide the arrow of time?

**twinheterodox**  
Prepared with Codex

[Read the paper](output/pdf/hiding-the-arrow-of-time.pdf) · [LaTeX source](paper/hiding-the-arrow-of-time.tex) · [Verification archive](output/pdf/hiding-the-arrow-of-time-checks.zip) · [References](sources/README.md)

A movie of blinking lights is played forwards or backwards with equal probability. Every light updates from nearby information and can share fresh randomness with its neighbors. Each light then flips independently with probability 1%. The noisy frame is the entire state that survives to the next tick.

One viewer may choose new sites after every answer and keep watching indefinitely. Another gets just two complete frames. Can the first viewer learn **exactly nothing** about the direction while the second viewer almost always gets it right?

## What the shape of the screen decides

Write $w$ for the short side and $L$ for the long side. The first viewer gets a fixed positive fraction of the sites in every frame. First suppose the interaction range must stay bounded as the screens grow.

| Screen | What the paper proves |
| --- | --- |
| $w=o(\log L)$ | If the first viewer gets no information, the best two-frame success probability tends to one half. |
| $w\geq\delta\log L$ for any fixed $\delta>0$ | Such movies exist. Each frame is uniform. The two-frame error can be exponentially small in $w$, and the exponent has optimal order. |
| A square with $N$ lights | The optimal order of the negative log error is $\sqrt{N}$. |

**How much farther must a light reach on a narrow screen?** One fixed positive viewing fraction works for every shape when the range $r$ can vary. For that fraction the least range giving at least 75% success from two full frames is of order

$$\max\{1,(\log L)/w\}.$$

Even a single row works with logarithmic range. For $w\sim\delta\log L$, the required fixed range grows like $1/\delta$ as $\delta$ tends to zero. If $r\ge r_*$ and $rw\ge C\log L$ for sufficiently large absolute constants $r_*,C$, the best possible two-frame error has order $\exp(-\Theta(rw))$. The paper leaves the sharp transition constant open.

**What if each light keeps its fresh randomness private?** At the same viewing fraction, [Proposition 10](output/pdf/hiding-the-arrow-of-time.pdf#page=20) shows that the least range rises to order $L$ on every screen shape. Even on a square, a sublinear range forces the two playback orders to have identical laws under the blindness requirement. At range $L$, the old frame can supply the randomness the lights need to share. With 33 source lights and 16 response lights, four readings per frame reveal nothing. A simple test using two complete frames succeeds about 99.47% of the time.

The rules can vary from site to site and between screens. A single spatially homogeneous rule on growing squares remains a separate question. The result concerns statistical inference of playback order. It makes no estimate of heat dissipation.

## A small example

[Section 4](output/pdf/hiding-the-arrow-of-time.pdf#page=7) gives a 28-light movie that illustrates the observation problem on one fixed screen.

| Access | Success |
| --- | ---: |
| Any five lights per frame, even with adaptive choices over unlimited time | 50% |
| Six specified lights per frame for two frames, using a parity test | 94.2921190432% |
| Two complete frames, using the optimal decision | 99.9478649721% |

For this type of movie, the smallest set whose parity reads the hidden bit gives the exact threshold. At or above it, repeated pairs of frames suffice for arbitrarily reliable decisions on a fixed screen. Repeating the 28-light example across a larger screen would leave the threshold at six. Sections 5–10 construct screens on which the number of readings needed for *any* advantage grows in proportion to the area.

## Lean

The [Lean formalization](https://github.com/twinheterodox/combinatorics-and-probability/blob/89a88dc2ed912e6ef45e6554bfdb78b1874f555d/hiding-the-arrow-of-time/lean/README.md) proves the width and range bounds in Theorem 1, their consequences for the optimal two-frame error and least range, the strip estimate in Lemma 2 and the private-seed bounds in Proposition 10. These results require no additional hypotheses. The guide lists the twelve statements and explains how to check them. The numerical examples and separate statements of the other intermediate lemmas are outside the selection.

## Reproduction

From this directory run

~~~sh
python3 checks/check.py
python3 tools/build_paper.py
~~~

The [finite checks](checks/README.md) require Python 3.10 or later and only its standard library. The build additionally needs pdfLaTeX with New TX, AMS packages, microtype, geometry, booktabs, TikZ and hyperref, and Poppler's pdfinfo. It uses the [repository license](../LICENSE), compiles twice in clean directories, builds the archive twice, compares the outputs byte for byte and replays the checks after extraction. See the [build record](paper/build-record.json).

The project-owned material and verification bundle are distributed under [Apache License 2.0](../LICENSE).

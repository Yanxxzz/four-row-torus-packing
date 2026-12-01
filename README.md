# Packing chromatic numbers of four-row toroidal grids

**Wang Jia Hao** · [Paper (PDF)](pdf/paper-en.pdf) · [中文论文](pdf/paper-zh.pdf) · [Lean proofs](lean/) · [中文说明](README.zh-CN.md) · [Versioned downloads](https://github.com/Yanxxzz/four-row-torus-packing/releases/tag/v1.2.0)

[Complete submission package](https://github.com/Yanxxzz/four-row-torus-packing/releases/download/v1.2.0/four-row-tori-submission-v1.2.0.zip) · [File guide and arXiv submission details](submission/README.md)

How large a label is necessary on a four-row grid when opposite sides are joined and two vertices labeled $i$ must be more than $i$ steps apart? This repository gives the exact answer for every width $q\ge3$, together with optimal colorings and programs for the computer-assisted parts of the proof.

## Classification

Write $f(q)=\chi_\rho(C_4\square C_q)$. For $q\ge31$,

$$
f(q)=\begin{cases}
11 & q\text{ odd},\\
9 & 16\mid q,\\
10 & q\text{ even and }16\nmid q .
\end{cases}
$$

The least eventual period is 16. Across all widths the maximum is 14, attained only at $q=11$. Table 1 of the paper gives the 28 values for $3\le q\le30$.

Nine colors suffice exactly when $q\in\{3,4,8\}$ or $16\mid q$. The sharp starting width for the divisibility test is nine. At the three exceptional widths there are 2,721,600, 2,911,680 and 2,304 labeled colorings, respectively. At $q=16s$ there are $8(64+16\cdot4^s)$. Appendix B derives the local motifs using four-row distance tables. [Window proof](manuscript/cores-en.tex) · [All-width count in Lean](lean/Paper.lean)

![A four-row, eleven-column toroidal coloring. The unique cell with label 14 is in row 2, column 9, using zero-based coordinates.](figures/width-11.png)

**An optimal coloring at width 11.** Opposite sides are joined. The displayed labels attain 14. With at most 13 labels, the two surviving first-color layouts can cover at most 43 of the 44 vertices (Section 3.2).

## Check the formal proofs

The Lean 4.19.0 project proves the classification for every width, the least eventual period and its first width, the twenty-column lemma, both nine-coloring counts, and the minimum number of tens in a fixed template. The finite checks are part of the build. In a checkout with the pinned Lean toolchain, run the following commands. [Theorems and proof methods](lean/README.md) · [Theorem audit output](lean/audit.txt)

~~~sh
cd lean
lake build
lake env lean Audit.lean
~~~

## Reproduce a result

From the repository root, print an optimal coloring or check the displayed finite table and constructions. These commands use Python 3.10 or later and its standard library.

~~~sh
python -B verification/calculator.py 11 --show
python -B verification/calculator.py 32
python -B verification/audit_witnesses.py --style manuscript/fourrow.sty
~~~

The first command prints the matrix pictured above. The second prints `q=32: exact 9`. The third checks all 28 entries in the finite table and verifies witnesses for each width from 3 through 256 by distances obtained from the graph.

| Claim | Reproduction command from the repository root | Reference output |
|---|---|---|
| Eight-column motif, weighted capacities and row parity | `python -B verification/window_structure.py` | [Distance tables](verification/window-structure.txt) |
| All labeled nine-coloring counts for widths 3 through 9 | `python -B verification/small_nine_classes.py` | [Counts](verification/small-nine-counts.txt) · [Independent vertex search](verification/small_nine_graph.cpp) |
| Recheck the optimum at width 11 (witness and capacity certificate) | `python -B verification/calculator.py 11 --solve` | [Width-11 certificate](verification/certificate_11.py) |
| Finite bounds, cyclic constructions and fixed-template counts | `python -B verification/verify.py` | [Transcript](verification/verification.txt) |
| The two first-color orbits at width 11 and the tight capacities at width 23 | `python -B verification/audit_profiles.py` | [Finite profiles](verification/audit-profiles.txt) |
| Odd widths $q\ge11$ exclude ten colors | `python -B verification/certificate_parity.py` | [Four extension rounds](verification/odd-parity.txt) |
| The complete width-30 lower-bound computation | `python -B verification/certificate_30.py` | [Orbit and exact-cover counts](verification/verification-30.txt) |
| Independent SAT encoding for the four cores and eight terminal words | `python -B verification/audit_local_sat.py --counts` | [Variables, clauses and decisions](verification/audit-local-sat.txt) |

Without `--solve`, the calculator reports the proven value. With `--solve`, it validates a witness and excludes the next smaller palette. Width 11 uses its capacity certificate. Other widths use complete backtracking, which can be slow. To repeat the original independent checks of the twenty-column lemma and the vertex-by-vertex small counts, run

~~~sh
g++ -O3 -std=c++17 verification/local_window.cpp -o local_window
./local_window
python -B verification/local_window_sat.py
g++ -O3 -std=c++17 verification/small_nine_graph.cpp -o small_nine_graph
./small_nine_graph
~~~

The parity and width-30 scripts compile C++17 programs using `g++` or `clang++`. The width-30 program uses 128-bit integers. The separate SAT check uses `python-sat` with the `cadical195` solver. To rebuild the unrestricted nine-column transition graph with a C++17 compiler on Linux or macOS, run the following commands. The final graph has 800 states and 40 cyclic components, all of period 16. [Nine-column transcript](verification/nine_windows.txt)

~~~sh
g++ -O3 -std=c++17 verification/nine_windows.cpp -o nine_windows
./nine_windows
~~~

## Manuscript and citation

The English and Chinese manuscripts share the tables, bibliography and phase diagram. From `manuscript/`, compile `paper-en.tex` with pdfLaTeX or `paper-zh.tex` with XeLaTeX. Run the engine at least twice to resolve cross-references. [LaTeX sources](manuscript/)

Wang Jia Hao. *Packing chromatic numbers of four-row toroidal grids*. Preprint and computational supplement, 2026. [Version 1.2.0](https://github.com/Yanxxzz/four-row-torus-packing/releases/tag/v1.2.0) · [Citation metadata](CITATION.cff)

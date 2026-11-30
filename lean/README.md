# Lean proofs for four-row toroidal grids

[中文定理索引与复核命令](https://github.com/Yanxxzz/four-row-torus-packing/blob/v1.2.0/README.zh-CN.md#用-lean-核验)

This supplement formalizes the mathematical conclusions of *Packing chromatic numbers of four-row toroidal grids*, by Wang Jia Hao. In Lean, a vertex is a pair `(column, row)` of type `Fin q × Fin 4`. The manuscript writes the coordinates in the opposite order. `GraphPackingK` requires labels in $\{1,\dots,k\}$ and tests the length of every edge walk between distinct vertices of equal label. `ExactNumber q k` gives a coloring with palette $\{1,\dots,k\}$ and proves that every admissible palette has size at least $k$. [Definitions](Recheck/Nine.lean) · [Product graph and distance](FourRow/Graph.lean)

## Reproduction

Use the toolchain in `lean-toolchain` (Lean 4.19.0). The project uses the Lean distribution and its standard library. Run these commands in this directory.

~~~sh
lake build
lake env lean Audit.lean
~~~

The first command builds the default target `Paper`, including the finite evaluations. On a fresh checkout the exclusion at width 23 takes several minutes. The second command prints the axioms used by each listed theorem. Finite computations proved with `native_decide` depend on the Lean compiler through `Lean.ofReduceBool`. The explicit nineteen-column counterexamples and the sixteen-column coloring are checked by kernel reduction. [Entry point](Paper.lean) · [Audit commands](Audit.lean) · [Verified output](audit.txt)

## Theorems

The namespace of a declaration under `Paper/` is `FourRow.Paper` unless stated otherwise.

| Manuscript result | Public declaration | Source |
|---|---|---|
| Theorem 1.1. Exact minimum for every $q\ge3$, including all 28 entries at $3\le q\le30$ | `full_classification` | [Classification](Paper.lean) · [Finite cases](Paper/SpectrumCore.lean) · [Table values](Recheck/FiniteUpper.lean) |
| Theorem 1.1. Least eventual period 16 and earliest onset 31 among all positive periods | `period_and_onset` | [Period and onset](Paper/SpectrumCore.lean) |
| Theorem 1.1 and its consequences. The maximum 14 occurs only at width 11, with maxima 12 and 11 on the ranges beginning at 20 and 24 | `fourteen_maximum`, `restricted_maxima` | [Maximum](Paper/OddCore.lean) · [Restricted ranges](Paper.lean) |
| Lemma 2.1. Cyclic concatenation of a base block and any number of compatible periods | `seam`, `all_upper` | [Seams](Paper/Seam.lean) · [Constructions](Paper/Upper.lean) |
| Lemma 4.1. The middle eight columns of a twenty-column strip contain exactly one nine, with both nineteen-column margin counterexamples | `FourRow.twentyColumnWindow_graph`, `FourRow.nineteenColumnWitness_graph`, `FourRow.nineteenColumnReflected_graph` | [Window and sharpness](FourRow.lean) |
| Appendix B. Every packing eight-coloring of the open eight-column strip contains one of the four seven-column motifs | `StripMotif.eight_column_motif` | [Actual strip, symmetries and motif](Paper/StripMotif.lean) |
| Theorem 4.2. On the infinite cylinder the nines occur eight columns apart in opposite rows. For $q\ge10$, a torus admits nine colors exactly when $16\mid q$ | `FourRow.cylinder_nine_positions`, `FourRow.nine_iff_sixteen_dvd`, `FourRow.exact_nine_iff_sixteen_dvd` | [Cylinder](Recheck/Cylinder.lean) · [Torus](Recheck/Nine.lean) |
| Theorem 4.3. Labeled nine-colorings at $q=16s$ number $8(64+16\cdot4^s)$, and the count is zero at all other $q\ge10$ | `labeled_nine_count`, `no_nine_count` | [Labeled count](Paper/AllNine.lean) |
| Theorem 4.3. Every nine-coloring at $q=16s$ has precisely one of eight labeled translates of the first three color classes | `unique_template`, `exactly_eight_templates` | [Template rigidity](Paper/Rigidity.lean) |
| End of Section 4.1 and Theorem 4.3. Nine colors suffice at widths 3, 4, 8 and multiples of 16. Nine is the sharp threshold. The labeled count holds at every width | `admits_nine_all_widths`, `sharp_nine_cutoff`, `labeled_nine_all_widths`, `small_nine_counts` | [All widths](Paper.lean) · [Ranking the small colorings](Paper/SmallCount.lean) · [Finite values](Paper/SmallValues.lean) |
| Theorem 4.3. On the two-way infinite cylinder label one occupies exactly one side of the bipartition | `cylinder_checkerboard` | [Finite strip restriction and the center catalog](Paper/CylinderChecker.lean) |
| Theorem 5.1. An odd width $q\ge11$ excludes ten colors. For odd $q\ge25$ the exact minimum is eleven | `no_odd_ten`, `odd_exact` | [Odd widths](Paper/Odd.lean) |
| Appendix A. In the fixed template, the distances from a hole to classes 1, 2 and 3 are 1, 2 and 2. The minimum separations within those classes are 2, 4 and 4 | `hole_distances`, `class_distances` | [Template distances](Paper/LowDistances.lean) |
| Lemma A.1. Every four consecutive hole pairs in a nine-color extension of the template contain a nine | `four_pairs` | [Four pairs](Paper/SingleTen.lean) |
| Theorem A.2. The fixed template has $64+16\cdot4^s$ completions at $q=16s$, and none at the other admissible widths | `fixed_nine_count`, `fixed_nine_empty` | [Fixed count](Paper/Fixed.lean) |
| Theorem A.2 and its proof. For $4\mid q$ and $q\ge16$, exactly one ten is possible iff $16\mid q$. The minimum number is zero at multiples of 16 and two otherwise | `single_attainable`, `fixed_defect` | [One ten](Paper/OneUse.lean) · [Exact minimum](Paper/Defect.lean) |

Here $s\ge1$. Counts are expressed by `HasCard`, an explicit bijection with `Fin n`. Rows, columns and labels retain their identities throughout the count. [Bijections](Paper/Catalog.lean)

## Finite evidence

**Local ten-color obstructions.** For each of 69 prescribed first-color layouts, the checker covers its remaining vertices by separated classes labeled 2 through 10. A leaf of the certificate assigns nonnegative integer weights to the vertices. Each class can contribute at most the largest weight of one of its possible sets. A strict deficit excludes a coloring. An internal node splits on membership of a specified vertex in a candidate set for one class. Both children must close. The certificates use 131 weighted leaves and 62 binary splits. For the word `14a5a14a5a14`, where `a` is the hexadecimal mask 10, the thirty holes have total weight 93. The nine class bounds are $24,17,12,9,8,6,6,5,5$, whose sum is 92. [Soundness](Paper/Weighted.lean) · [Integer certificates](Paper/WeightedData.lean) · [Application to actual colorings](Paper/AllChecks.lean)

The same local checks force the maximal first-color class of any ten-coloring at width at least eleven to alternate between the two pairs of opposite rows. At widths 22 and 30 the other nine labels then cover at most 42 of 44 holes and 58 of 60 holes, respectively. [Checkerboard rigidity](Paper/CheckerRigidity.lean) · [Exceptional even widths](Paper/CheckerBounds.lean)

**Counting.** With a nine fixed at the origin, a forty-eight-column checked search restricts the middle sixteen columns to 32 possible blocks. Sixteen blocks can only be followed by themselves. The other sixteen form four groups of four in which every ordered pair is compatible. Counting labeled cyclic words and restoring the unique nine in the initial eight columns gives the formula above. The fixed-template bijection restricts the same parametrization to the prescribed first three colors. [Exhaustion](Paper/CenterCheck.lean) · [Block transitions](Paper/BlockGraph.lean) · [Cardinality](Paper/Count.lean)

**One exceptional ten.** On four ordinary pairs of holes, a finite transition check verifies that every walk of length 15 can be replaced by one of length 7 with the same endpoints. It also excludes the relevant short paths across a single exceptional pair. Lifting the ordinary and exceptional pairs from a physical coloring then gives the divisibility implication for arbitrary circumference. Separate cyclic constructions attain the minimum. [Path check](Paper/PairCheck.lean) · [Period reduction](Paper/PairWord.lean) · [Graph-to-pair proof](Paper/SingleTen.lean)

At the three exceptional widths, a separate finite proof indexes the distinct accepted color words by a finite interval. Acceptance is equivalent to the graph-walk packing condition. Any label at least as large as the graph diameter can occur only once. Lean proves that choosing among the remaining such labels multiplies the branch count by their number, then uses this identity to evaluate the interval length. Two independent programs count by separated color classes and by placing labels on the vertices. Appendix B gives a separate distance-table proof of the local motifs. [Enumeration proof](Paper/SmallCount.lean) · [Singleton labels](Paper/SingletonCount.lean) · [Distance-table verifier](../verification/window_structure.py)

The original window counts, orbit counts, matrix traces and independent SAT runs have their own reproducibility programs and transcripts. The theorem map identifies the alternative arguments used in Lean. [Computational supplement](https://github.com/Yanxxzz/four-row-torus-packing/tree/v1.2.0/verification)

Lean also checks the ordinary four-pair graph has 1,440 distinct states and 1,192 edges, the marked bridge in the first slot has 52,720 ordered endpoint pairs, and the seven-step and fifteen-step Boolean relations coincide. [Appendix transfer tables](Paper/PairTable.lean)

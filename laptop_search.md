# Direct sums research index

Use the [living overview](pdf/direct_sums.pdf) or the [collected edition](pdf/direct_sums_collected.pdf) for current conclusions, with [one master source](tex/direct_sums.tex). The sections below preserve the history of the search.

## Edge coverings and powers fourteen and seventeen

[The covering paper](pdf/spare_colors.pdf) proves an exact covering formula on a family of multigraphs, gives limiting rates and proves P₁₄ = 33 and P₁₇ = 40 for two dimension-two examples. This completes the spectrum for each power from 2 through 14 and at 17. The [finite checks](search/spare_colors.py) and [their output](research/fan-tests.log) are separate from the written upper proofs.

## The eight-input direct-sum problem

For ordinary DS dimensions three and three, the sharp product dimension is **eight**. An eight-input witness requires **five or more joint labels at an input with two noninjective projections**, **at least four nonbinary positions in each factor** and **at least 2,560 rows**. No four-label profile survives. [Original COLT problem, Question 6](https://proceedings.mlr.press/v247/hanneke24c.html) · [Wang preprint, Theorems 6.2 and 7.1](https://github.com/Lixiaoyiao/learning-theory-lean/blob/main/papers/01_direct_sums_learning_theory.pdf)

The [early eight-input reduction](eight_point_reduction.md) explains the 1,280-row bound that preceded the stronger restrictions.

## The sharp product formula

[The ten-page proof](pdf/sharp_ds_products.pdf) and [LaTeX source](tex/sharp_ds_products.tex) give a construction attaining Wang's upper bound for **all positive finite ordinary DS dimensions**. The resulting range of attainable product dimensions is every integer from `max(a,b,a+b−2)` to `a+b+min(a,b)−1`. In particular **M(3,3) = 8**. A single finite class of dimension three on eight inputs attains the maximum in its square.

The proof is a research draft. Pages 3–4 reduce the problem to edge tuples with a color. Pages 5–8 construct them by induction. The overlap argument on page 8 is the main step. Page 9 handles unequal dimensions and the intermediate values. The proof is independent of the computations below.

The earlier notes record partial results obtained before this construction, including necessary conditions on the size and labels of any eight-input example. Their statements about the status of the unrestricted maximum describe that earlier stage of the work.


## Products of any finite number of factors

[The general proof](pdf/many_ds_products.pdf) and [LaTeX source](tex/many_ds_products.tex) give the full range for arbitrary positive marginal dimensions. For r factors, put kᵢ = dᵢ−1, S = ∑ kᵢ and K = max kᵢ. The product dimensions attainable by finite examples are exactly the integers from **max(K+1, S)** to **r+2S−K**. The bounds apply to arbitrary classes of those dimensions.

Page 11 gives a **universal countable class U_d** for each d. Using these same classes maximizes all products simultaneously, for any number of factors and even unequal dimensions. In particular U_d attains **(2d−1)r−(d−1)** for every power r. Any finite maximizer for one power is a maximizer at every shorter power. The new ingredient is a transfer of an occupied tag between participants on page 5. The graph systems on pages 7–10 are the ones used in the two-factor proof.

[The Lean theorem](lean/Many.lean) checks both bounds for arbitrary total function classes, finite examples for every intermediate dimension and the maximum for each power. From the project directory, `bash lean/check_many.sh /path/to/lean-3.51.1-linux/bin` rebuilds from source and replays all 1,234 declarations. [AllProducts.lean](lean/AllProducts.lean) adds the universal classes, all shorter powers and the full interval for partial classes using fully defined traces. The independent replay of `bash lean/check_all_products.sh /path/to/lean-3.51.1-linux/bin` checked 1,475 declarations.

The [direct check](search/many_factors.py) expands a dimension-two example. For three copies it verifies all 20 marginal triple projections and all 1,046,784 required moves in a 130,848-row witness at eight positions.

~~~sh
python search/many_factors.py
~~~
## A twelfth power of dimension 29

[The four-color construction](pdf/four_color_pairs.pdf) and [source](tex/four_color_pairs.tex) give a dimension-two class of 196 functions on 18 inputs with powers P₁₁ = 27 and **P₁₂ = 29**. Together with the earlier results, the possible dimensions at every power r from 2 through 13 are exactly r, r+1 and all integers from 2r to 3r−1. Pages 6–8 give a general upper bound for the multigraph construction and rule out equality when each vertex of maximum degree has at most one neighbor at maximum multiplicity, under the stated degree assumptions.

The proof is written. [The test](search/four_color_pairs.py) checks all 816 triples and the 110,592 local moves for the eleven-factor witness, plus a separate binary square on the twelfth factor.

~~~sh
python -B search/four_color_pairs.py
~~~

## When the two query inputs need to interact

[The proof](pdf/rectangular_compression.pdf) and [source](tex/rectangular_compression.tex) show that on the r-th power of H, any decoder with uniformly bounded VC dimension across the query splits needs width at least B(H)^r. The argument converts such a decoder to one using separate lists at the inputs while keeping a shared message. Pages 6–7 give the resulting obstruction and the communication lower bound. Pages 8–14 characterize all simultaneous profiles of ordinary and rectangular compression. These are written proofs.

[The test](search/rectangular_compression.py) checks 4,096 binary grids, 624 votes in which every candidate has a miss, the excluded-pair identity, 4,096 repetition tests and 100 two-factor spectra.

~~~sh
python -B search/rectangular_compression.py
~~~

## Compression with finite labels and total functions

[The finite-label paper](pdf/finite_label_compression.pdf) and [source](tex/finite_label_compression.tex) fill all intermediate values of B(F ⊗ G) between max(al,kb) and ab for total classes with compression widths a,b and PAC widths k,l at least two. The examples use exactly a and b labels. See page 11 for prescribed local covers, β and simultaneous pair widths.

Pages 3–10 give the exact cost of a shared background label with replicated inputs and independent erasures. This yields a sharp minimum at all powers within that model. For general finite-label total squares we have the full interval when K ≥ 3. At B = 3 and K = 2, the constructions give 7, 8 and 9. The general lower bound is six.

The proof is written, using [the diagonal construction](pdf/compression_by_diagonals.pdf). [The checks](search/erasure_widths.py) include 27,900 direct erasure counts, 73,327 pair patterns and 90 conditional spectra.

~~~sh
python -B search/erasure_widths.py
~~~

## A shorter proof of the compression classification

Start with [All product widths for list compression](pdf/compression_by_diagonals.pdf) and its [LaTeX source](tex/compression_by_diagonals.tex). The proof of the complete projection criterion uses just the diagonal coloring lemma. At a stage for word set D, the visible label of mark ω at position i is ωᵢ. To decode a subset S of tracks, use the whole restriction of a mark to S as the hidden value. Pair relations are functional in one direction, so a single hidden value determines every visible letter. Each m-factor product in the examples uses at most m retained records and a finite state. The earlier proof is preserved in [all_widths.pdf](pdf/all_widths.pdf).

This is the compression version of the question. The [COLT direct-sums paper](https://proceedings.mlr.press/v247/hanneke24c.html) asks for **PAC list width** in Question 5. Wang's Theorem 5.1(b) answers the literal question. The compression version appears in [List Sample Compression and Uniform Convergence](https://proceedings.mlr.press/v247/hanneke24b.html), Appendix C, Question 6.

[DiagonalTables.lean](lean/DiagonalTables.lean) verifies simultaneous selection, independent public tables, survival and list size for all repetitions, conditional on the diagonal coloring lemma. The clean checker accepted 308 declarations. [CompressionProfile.lean](lean/CompressionProfile.lean) verifies necessity. The coloring lemma, ordered host and assembly have written proofs.

~~~sh
bash lean/check_diagonals.sh /path/to/lean-3.51.1-linux/bin
~~~
## An eighth power of dimension nineteen

[The three-color construction](pdf/gated_pairs.pdf) and [LaTeX source](tex/gated_pairs.tex) give a dimension-two class of 123 functions on 12 inputs with seventh power dimension 17 and **eighth power dimension 19**. The resulting list of dimensions for one class of dimension two is complete through power eleven and at thirteen. For r = 2,…,11 and r = 13 the list consists of r, r+1 and every integer from 2r to 3r−1.

For every integer k ≥ 2 the paper determines every power. With r = (2k+3)q + s, 0 ≤ s < 2k+3, the loss from 3r is 4q + 2⌊s/(k+1)⌋ + min(2, s mod (k+1)). The limiting rate is 3−4/(2k+3). [The direct tests](search/gated_pairs.py) include every triple projection for k = 2, 3, 4 and 10,800 local move checks that lift to an eighth-power witness of 481,579,499,520 rows. The general results have written proofs.

~~~sh
python -B search/gated_pairs.py
~~~
## Moving windows and exact delays

[The moving-window paper](pdf/cycle_windows.pdf) and [LaTeX source](tex/cycle_windows.tex) give finite classes of DS dimension two with the exact profiles **2r+⌊r/t⌋** and **3r−⌈r/t⌉** for every choice of t ≥ 2. Thus the first gain over 2r can occur exactly at any prescribed power and the first t powers can also be the only ones attaining the general maximum. The first example takes just fourteen labels even for large t.

Pages 9–11 improve the rate bound for all classes of radius three with at most N inputs or functions to **3−2/(N−1+⌊(N−2)/2⌋)**. Pages 12–13 give the full attainable dimensions at powers 6, 7, 9 and 10 for one class of dimension two.

[The window tests](search/cycle_windows.py) include 837 proper projections and all 2,688,728 representative moves at the third power. These are written proofs with finite checks.

~~~sh
python -B search/cycle_windows.py
~~~

## Powers of one fixed class

[The powers paper](pdf/ds_powers.pdf) and [LaTeX source](tex/ds_powers.tex) show that a **fixed finite class** of dimension d ≥ 2 has limiting rate strictly less than 2d−1. For a class with at most n inputs or n+1 functions the shortfall per factor is at least (d−1) exp(−(n−d)/(d−1)). The proof counts intersections of the sets of possible moving factors with arbitrary subsets of factors.

For dimension two an r-fold power can have dimension r or r+1 or at least 2r. In particular three identical dimension-two factors cannot give five. For every d ≥ 2 every integer from 2d−2 to 3d−1 is attainable by a square of identical factors. A cycle of binary prefixes and suffixes supplies the value 2d−1.

A **fixed finite alphabet** still allows the full limiting rate. In dimension two, seven labels suffice. Pages 8–13 give the exact powers of finite examples. The class with 51 functions on six inputs has power dimensions **2r+⌊r/3⌋**, hence a limiting rate of 7/3. Together the examples resolve the spectra for all powers through five at dimension two.

Pages 14–16 show that the first strict gain over the sum can occur arbitrarily late. For every t ≥ 2 a finite dimension-two class has dimension 2r for all powers r < t but dimension 2r+1 at r = 2t−1. The proof uses a cycle of color labels and the minimum number of inputs needed by a table in which each row can move in three positions.

[The seven-label check](search/matched_pairs.py) tests all 120 identifications of the five nonconstant inputs of the two-pair example. [The cycle check](search/delayed_pairs.py) checks all proper projections through four pairs and all 41,472 row orbits of a 4,976,640-row five-factor witness.

[Independent finite checks](search/power_tests.py) cover 3,240 exact counting identities, all label slices in three finite instances and up to 138,240 moves in a cycle witness.

~~~sh
python search/power_tests.py
python -B search/matched_pairs.py
python -B search/delayed_pairs.py
~~~
## What an extremal power needs

[The sparse powers paper](pdf/sparse_powers.pdf) and [LaTeX source](tex/sparse_powers.tex) give tight costs for dimension-two classes whose functions differ from a common reference on at most three inputs each. To reach 3r−1 at power r ≥ 3 requires **exactly 2r+1 inputs at minimum**, order r² functions and **order √r labels**. The lower bounds apply to every factor even when the factors differ. One construction meets all three orders simultaneously, using a 19-row table with one singleton line. A second bound gives the tradeoff when one distinguished input can have more labels than the others.

At this radius, the best limiting rate with n inputs or n functions falls short of three by order 1/n. A fixed alphabet still permits limiting rate three. The radius assumption is important. The unrestricted cost of exact maxima on a fixed alphabet remains open here.

The [finite checks](search/sparse_powers.py) use the assignment enumerator from [many_factors.py](search/many_factors.py). They include all 1,796,352 moves at r=3, all 1,140 triples at r=10 and two asymmetric choices of the label counts at r=7. The proofs are written and independent of these checks.

~~~sh
python -B search/sparse_powers.py
~~~


## Different marginal and product ranks

[The higher-rank paper](pdf/cross_rank_ds.pdf) and [LaTeX source](tex/cross_rank_ds.tex) study DS at rank k on the first side, rank ℓ on the second and rank q on the product. For k,ℓ ≥ 2 and kℓ < q+1 ≤ 2kℓ−max(k,ℓ), marginals of dimensions a,b realize every value from the minimum through **a+b+min(a,b)**. For all q ≥ kℓ a restriction to disjoint groups of positions gives **m+1 ≤ (a+1)(b+1)**. In particular at a=b=1 the maximum in the displayed construction range is three. [Lean proof](lean/RankUpper.lean) and [offline check](lean/check_rank.sh). Whether larger values are possible for general a,b remains open.

Pages 12–13 show that the six-label construction at k=ℓ=2, a=b=1 is optimal among classes in which every row in both factors uses a designated label on at least one of the same two positions, with two designated choices per position. This restriction leaves the alphabets unrestricted. Pages 14–15 give a weighted test for a proposed marginal and [a 60-row example](search/rank_barrier.py) in which the test rules out every partner of the prescribed dimension.

In the mixed case k=1, ℓ ≥ 2 and ℓ ≤ q ≤ 2ℓ−2, the maximum is **2a+b−1** whenever 1 ≤ a ≤ b+1. A many-factor construction and a sharp mixed regime appear on pages 8–10. [Three-input tests](search/rank_blocks.py) and [transfer tests](search/rank_transfer.py) check finite examples. The largest test counts the completions in each line of a 46,834,832,448-row selection using the partition into Cartesian products.

~~~sh
python search/rank_blocks.py
python -B search/rank_transfer.py
python -B search/rank_barrier.py
~~~
## Compression and local covers

[Compression rates for products and linear local covers](pdf/sparse_compression.pdf) and [LaTeX source](tex/sparse_compression.tex) concern a separate question, [Hanneke, Moran and Waknine, List Sample Compression and Uniform Convergence, Appendix C, Question 6](https://proceedings.mlr.press/v247/hanneke24b.html). Write B for the minimum list width using a bounded number of actual training records. For any one class of finite width, the exponential rate of B on independent powers is an integer. For mixed powers the rates are exactly the maxima of finitely many functions of the form ∏ aⱼ^nⱼ with positive integer bases. The examples realize each formula exactly.

For any q ≥ 2 the examples include a countable partial class with q labels, Natarajan dimension one, single-label cover numbers (q−1)n + o(n), and compression width q^r at every power r. This supplies the separation P=1, B=2 required by Wang’s parity reduction in the binary case. The [three-corner construction](pdf/width_three.pdf) gives independent binary factors with B=2 and joint B=3. The proofs in this draft are mathematical and are separate from the Lean verification of ordinary DS dimension.
## Joint widths and gaps in list compression

[The joint criterion](pdf/joint_widths.pdf) and [LaTeX source](tex/joint_widths.tex) specify exactly which four profiles of PAC, local covering and the two compression widths occur on all finite independent products. Page 7 gives a finite decision method. Pages 9–11 prove a sharp bound on word families with prescribed sizes of pair projections.

If B(H) = h+1 and β(H) = h, a square of width h(h+1) forces every power to have the minimum width (h+1)h^(r−1). Any larger square increases this by at least h^(r−2). With B(H) = 3 and β(H) = 2, the possible widths for three copies are **12 and 14 through 27**. Pages 13–14 give the full third-power formula.

[Finite tests](search/joint_widths.py) include 2,730 candidate cube widths and all 59,049 partial orientations of the complete graph on five vertices. The classification and sharp word bound have written proofs.

~~~sh
python -B search/joint_widths.py
~~~

## All compression widths of independent products

[The characterization](pdf/all_widths.pdf) and [LaTeX source](tex/all_widths.tex) give a necessary and sufficient condition for all mixed widths of compression by a bounded number of labeled records and a fixed finite set of states. For each product there must be a set of words the size of its width, on the marginal alphabets, with every coordinate projection bounded by the width of the corresponding subproduct. Together with monotonicity and width one on the empty product this is sufficient.

The criterion gives a finite decision procedure for prescribing finitely many widths. All values from a through aʳ occur at the rth power of a width-a class. A binary partial class can have widths 2, 4, 7, 7, 7, … and a different one can have widths 2, 4, 7, 11, 16, … . Both use the same seven words for the third power.

The construction uses the three-corner and diagonal coloring results of [width_three.pdf](pdf/width_three.pdf). The [formal necessity proof](lean/CompressionProfile.lean) and [hidden-mark counting theorem](lean/HiddenCount.lean) have independent Lean replays. The realization argument remains a written proof. [The separate checks](search/all_widths.py) include all 20,736 candidate first-track assignments to eight words in the seven-word example and all 7,580 nonempty downsets of binary words of length five.
## Three corners without four

[The finite proof](pdf/three_corners.pdf) and [LaTeX source](tex/three_corners.tex) give a second proof of the graph theorem used in the compression constructions. For any p there are two graphs for which a four-coloring avoids every monochromatic product of two edges, yet every p-coloring gives three equal corners in some product of edges.

The new estimate bounds how often two families of sign strings can agree on all the vertices of some hyperedge. The proof uses a bounded number of coordinates independent of the graph size, a random choice by parity on each edge, and an interpolation argument for rotations of Gaussian inputs. The vertex cover argument is on page 9.

[The independent tests](search/three_corners.py) include every hypergraph on four vertices with edges of size at least two and 10,420,224 instances of the exact agreement inequality in forests. The general theorem has a written proof.

## Every classical compression width between the endpoints

[Width three for independent factors and the full compression spectrum](pdf/width_three.pdf) and [LaTeX source](tex/width_three.tex) give a construction for Wang’s independent width-three question and its generalization. For any marginal widths a,b all integers from **max(a,b) through ab** occur as the product width w. The selected examples have pure power widths a and b at every positive multiplicity, and mixed power width w whenever both factors occur. In particular one binary partial class has successive widths **2, 3, 3, 3, …**. Completion by private labels gives total classes. The partial examples can have linear single-label covers on finite restrictions.

For a first reading, pages 3–6 explain the finite coloring results and how one graph pair per ordered pair of sites handles the information in retained records. Pages 7–11 prove the compression assertions conditional on the coloring results. The main new probability argument is on pages 14–22, especially the transfer of zeros on pages 18–20. Pages 23–25 give the separate construction for repeated factors.

[Finite checks](search/width_three.py) test 12,587,125 parameter choices, 88,073 deletion patterns, a four-by-four coloring example, all four-bit word families, 33,866 Walsh eigenvalues and 92,624 implications for supports. **The theorem has a written proof.** The finite checks do not replace the limit argument and the earlier Lean compression theorem does not include this construction.

~~~sh
python -B search/width_three.py
~~~

## Compression on repeated tasks

[Powers of a compression class](pdf/compression_powers.pdf) and [LaTeX source](tex/compression_powers.tex) determine the sharp simultaneous bounds given all single and pair widths, including all squares. With binary marginal widths the largest width of a product is the number of cliques, counting the empty clique, in the graph connecting two positions when their pair width is four. Pages 5–11 show how to realize profiles given by finite sets of words whose membership is determined by pairs.

If B(H) = 2 and the square has width at most three, the only possible power sequences are **1 + min(r,M)**, for any positive integer M or infinity. All occur on binary partial classes with linear local covers. The general formula on pages 12–14 applies when pair lists can be chosen to be forests.

For arbitrary finite width let a be the integer exponential rate and u(r) the width on the rth power divided by a^r. Then **u(r) converges to a finite limit or is at least 1 + r/a for every r**. Every real polynomial exponent at least one is attainable, even on a binary alphabet with a=1. A fixed class can have two different lower and upper polynomial exponents. The final pages prove the full range of pairs.

[The finite checks](search/compression_powers.py) cover 642,832 tests of row and column restrictions, all 65,535 nonempty families of four-bit words and 980 ternary downsets. The proofs use the coloring results from [the width-three paper](pdf/width_three.pdf) and have not been formalized in Lean.

~~~sh
python -B search/compression_powers.py
~~~

## Compression on arbitrary alphabets

[Product bounds for list compression](pdf/compression_products.pdf) and [LaTeX source](tex/compression_products.tex) introduce β. Keep the record and list budgets uniform, while allowing a different finite state set at each upper bound on the sample size. Write K for realizable PAC list width, B for compression width with a fixed state set, and P for polynomial local cover width.

* K ≤ β ≤ B, β multiplies exactly, and B(F ⊗ G) ≥ max(B(F)β(G), β(F)B(G)) even for infinite alphabets. If two factors of width two give width three, both must have β = 1. [The newer example](pdf/width_three.pdf) achieves it.
* Whenever one list size has finite DS dimension, finiteness of DS and Natarajan dimensions agrees at every list size. In particular DS₁ is O(DSₖ + N₁ log(2k)) when DSₖ is finite. The proof uses weighted list predictions and counting on a pseudocube. [Finite checks](search/list_prediction.py) test its density and counting inequalities.
* [The Lean proof](lean/Compression.lean) checks the product statements for B and β. A clean replay in leanchecker verified 545 declarations. The PAC and dimension comparisons and the following rate classification have written proofs.
* For finite-alphabet partial classes we determine the simultaneous functions of mixed products for K, β, P and the exponential growth rate of B. Even on a binary alphabet, P = K = 1 and β = B = 2 are compatible with linear local covers. Such a factor forces exact multiplication with every partner.
## Graph dimension and repeated products

[Graph dimension of powers](pdf/graph_powers.pdf) and [LaTeX source](tex/graph_powers.tex) address the graph part of COLT Question 6. With base-two logarithms, the maximum graph dimension at power r of a class of graph dimension d ≥ 1 is **rd(log r + log log r + O(1))**. For each d one fixed countable binary class attains this estimate.

For graph dimension one, take any reference function and group functions by the inputs where they disagree with the reference. The sets of functions disagreeing at a given input are nested or disjoint. Theorem 2 gives the full growth classification from this structure. The singleton example grows as r log r + O(r). The indicators of the empty set, star centers and each center with one leaf have the extra r log log r term. Proposition 6 gives exact maxima three and six for powers two and three.

Pages 15–19 give the transition at fixed edge length for periodic cubes and separate the second terms for periodic boxes and cubes. [The finite checker](search/graph_powers.py) verifies the small cases and tests intermediate estimates. The seven-position exclusion in Proposition 6 uses its finite enumeration. The asymptotic proofs are analytic. These results have not been formalized in Lean.

~~~sh
python -B search/graph_powers.py
~~~

## Formal proof in Lean

[The checked theorem](lean/Spectrum.lean) covers the entire interval, the maximum for every pair of positive finite marginal dimensions and the special case **M(3,3) = 8**. The [definitions](lean/Dimension.lean) allow arbitrary domains and label types and require a finite nonempty set of participating rows. The [guide](lean/README.md) explains the indexing convention and two small variations in the construction.

The [script](lean/check.sh) compiles the sources in a fresh directory, exports the theorem with its dependencies and replays it in leanchecker. This uses only Lean 3.51.1 and its core library. The exported proof checked 1,113 declarations and used only the three standard axioms of propositional extensionality, quotient soundness and classical choice.

~~~sh
bash lean/check.sh /path/to/lean-3.51.1-linux/bin
~~~


## An explicit square on eight inputs

[The finite example](pdf/explicit_eight.pdf) and [LaTeX source](tex/explicit_eight.tex) give a separate check of the eight-input result. The [data](search/eight.dat) specify a class with 13,239,408 rows. The [Python checker](search/explicit_eight.py) verifies the moves and three projection tests by translations. The [C++ checker](search/verify_eight.cpp) works with every copy and can test all 35 relevant four-input projections on the full marginal. Both also accept [a second example](search/eight_large.dat) with 51,322,544 rows. The product moves follow from verified conditions for all marginal rows, without expanding the full joint set.

~~~sh
cd search
python explicit_eight.py
c++ -O3 -std=c++20 verify_eight.cpp -o verify_eight
./verify_eight < eight.dat
./verify_eight --all < eight.dat
~~~


## Two switches with a shared color

[The note](pdf/shared_color.pdf) and [LaTeX source](tex/shared_color.tex) give two constructions. In the first the dimension is three, the square has dimension seven and a proposed eight-input product takes exactly `2L+1` simultaneous rounds of deletion to empty. The marginal has `256L+1360` rows, with exactly 1,360 lacking the private move. Even after deleting rows, appending one arbitrary input cannot give five moves everywhere while keeping dimension three.

The second construction gives every edge pair as many private colors as desired. All four-input projections with the private input peel. The four choices of two tags and one slot per switch give dimension four.

[The checker](search/shared_color.py) includes the 23-cell pattern, the dimension and move tests, and explicit deletion on the path. The extended tests also check the first pass on all 2,611,456 joint rows for the shortest path.

~~~sh
python search/shared_color.py
python search/shared_color.py --test
~~~


## When each ordinary word carries a private cycle

[Independent cycles on a line](pdf/cycle_lines.pdf) and [the source](tex/cycle_lines.tex) give a rank test with arbitrary cycle lengths and no bound on the number of labels. It applies when the projection onto the ordinary inputs has dimension at most two, as happens whenever two fixed private labels on the same side occur over every ordinary word.

The all-six-cycle construction on the same two triples of private labels fails, even though its complete graph passes the previous obstruction. More generally, cycles of lengths four and six need binary rank at least five. Each private edge must belong to at least three distinct cycles in any such table, even with arbitrary lengths. The weighted test also applies after subdividing edges.

The 24-row example in the note is a minimal three-input pseudocube. The rank of its line-sum matrix is 24 over the binary field and 23 over the field of three elements. [The checker](search/cycle_lines.py) reproduces these ranks and tests the linear arguments.

~~~sh
python search/cycle_lines.py
python search/cycle_lines.py --test
~~~

## Cycles at two private inputs

[Cycles at two private inputs](pdf/private_cycles.pdf) and [the source](tex/private_cycles.tex) strengthen the earlier path argument. In any finite table of ordinary DS dimension at most a, for a at least three, with at least 2a−1 moves per row including p and q, every component of the bipartite graph on their labels has cycle rank at least four. Any number of parallel paths between two endpoints is impossible, whatever their lengths. This includes either marginal in the proposed eight-input construction with two private inputs on each side.

The key map records sums of binary cycles over words with prescribed values on at most a−2 other inputs. It is injective. This also gives a test for larger graphs by averaging over spanning trees and an obstruction to graphs that become forests on deleting one label. The graph test alone fails at the complete bipartite graph on three vertices per side. Existence at cycle rank four remains open in this note.

[The checker](search/private_cycles.py) tests the graph inequalities by exact rational arithmetic and checks the map by elimination on 116 examples.

~~~sh
python search/private_cycles.py
python search/private_cycles.py --test
~~~

## Ranks on three-input pseudocubes

[Line sums and three-input layers](pdf/line_sums.pdf) and [the source](tex/line_sums.tex) prove that the dimension of the span of functions of one input is at most max(N/2, (5N−8)/9) on a connected three-input pseudocube of N rows. Trees with binary cubes attached attain the second term for N = 9r+16 with r positive. In particular 25 rows can give rank 13. When every row belongs to an inclusion-minimal pseudocube the upper bound is N/2. All these estimates hold over any field. The note gives a sharp bound on a sum of ranks in arbitrary dimension as well.

The application tests any proposed marginal with three additional inputs and at most two nonzero ordinary slots per row. In particular, if its layers at occupied pairs are covered by minimal pseudocubes and the number of pairs is even at every triple without the all-zero word, some pair at some triple must lack both corresponding singletons. Pages 12 and 13 state the alternatives when these assumptions are removed. This is a restriction on a construction, leaving the unrestricted maximum at seven or eight.

[The checker](search/line_sums.py) verifies the examples by exact elimination and deletion, including both local tables from [Two tags and one private input](pdf/private_input.pdf).

~~~sh
python search/line_sums.py
python search/line_sums.py --test
~~~

## Two private inputs and parallel paths

[Private inputs and parallel paths](pdf/private_paths.pdf) and [the source](tex/private_paths.tex) give an alphabet-independent graph restriction. In a marginal of an eight-input witness, suppose two inputs always move. Draw the bipartite graph of their labels. Every component has cycle rank at least three. This rules out three internally disjoint paths with common endpoints at every length.

The main linear lemma applies whenever two classes of dimension at most r cover a table. Relations that annihilate all functions of at most 2r inputs have a basis with disjoint supports, each of size at least 2^(2r+1). The note also gives a 47-row dimension-two table with exactly three moves per row and two forest projections on pairs. Two such pairs are optimal on four inputs.

[The checker](search/private_paths.py) verifies the examples by direct deletion and exact linear algebra. The optional test includes 288 path projections.

~~~sh
python search/private_paths.py
python search/private_paths.py --test
~~~


## A seven-input product with many choices

[The note](pdf/choice_cubes.pdf) and [LaTeX source](tex/choice_cubes.tex) give a family of three-input tables with 28m+2 rows and 2^m minimal pseudocubes, all having identical projections to any two inputs. No nonzero weights can sum to zero on all lines, even in an arbitrary abelian group.

For m at least two the construction gives two factors of dimension three with 140m rows each. Their seven-input product has an explicit largest pseudocube of 16(28m)² rows. Against a factor of dimension b at least two, the maximum product dimension for this fixed first factor is exactly b+4. The example reaches the known lower bound seven. Page 7 explains why copying these choices onto two occupied slots cannot reach eight. Pages 8 and 9 give a formula for the dimension after adding three inputs subject to arbitrary choices over the old rows.

[The checker](search/choice_cubes.py) verifies the block, the exact product cores, and the dimension formula on small examples.

~~~sh
python search/choice_cubes.py
python search/choice_cubes.py --test
~~~


## Two tags and one private input

[Two tags and one private input](pdf/private_input.pdf) and the [LaTeX source](tex/private_input.tex) supply two tables with ordinary inputs X,Y, tags A,B and a private input Z. X,Y,Z always move. The tags must also move when both ordinary labels are positive. Both tables have dimension three. For every finite group of order q at least two the sizes are 156 q³ and 164 q³. For q equal to two, these are 1,248 and 1,312 rows and both are minimal under row deletion for those moves.

Placing the ordinary labels in two of four slots would give an eight-input product if each missing tag move could swap an assigned zero into either unused slot while preserving dimension. A move requested at a positive label forces extra moves at zero in a four-input projection. The first example fails this test. The second passes this test but is ruled out by combining pairs of copies. Just the moves at tag A above the two base words 01112 and 03102 force dimension four, even when some moves preserve assignments and others displace a zero. These statements use the placement model on page 7.

[The checker](search/private_input.py) includes the boxes and the two subgroup tables. The optional test constructs both examples over the groups of orders 2, 3 and the symmetric group on three letters.

~~~sh
python search/private_input.py
python search/private_input.py --test
~~~


## Squares forced by a spanning family

[Squares forced by a spanning family](pdf/marked_squares.pdf) and the [LaTeX source](tex/marked_squares.tex) give an alphabet-independent restriction on the graph of moves. Suppose all row functions are spanned by indicators on at most three inputs, with an input common to the indicators that are nonzero at each row. This is an extra condition. Page 3 proves it directly on the largest orbits when every such orbit has an internal move and the dimension is at most three.

With at least five moves at every row, the common input is unique and must change across the table. Every two edges across which it changes force at least one square. In the corresponding dimension-two setting, the extra condition is impossible even without assuming a symmetry group.

[The checker](search/marked_squares.py) computes the rank for proposed marks and verifies the graph counts. Its self-test compares 100 ranks by separate elimination and checks the counting identities on 256 graphs.

```sh
python search/marked_squares.py --test
```

## Three tags on two ordinary inputs

[Three tags on two ordinary inputs](pdf/three_tags.pdf) and the [LaTeX source](tex/three_tags.tex) give a dimension-three table with both ordinary moves at every row and all three tag moves when the ordinary labels are nonzero. The smallest displayed example has 1,536 rows. The construction works for any finite group of order at least two. Theorem 5 rules out turning this particular table into an eight-input marginal by adding just one varying input, even if some old rows are discarded.

The [checker](search/three_tags.py) rebuilds the table from two copies of a 98-row example and verifies the argument on the 192 base words. Its test also expands the examples for the cyclic groups of order two and three and the permutation group on three letters. The [search](search/coset_moves.py) is complete for any fixed base table and prescribed moves in the group model of pages 2–3.

```sh
python search/three_tags.py --test
python search/coset_moves.py --test
python search/coset_moves.py --example > /tmp/three-example.json
python search/coset_moves.py /tmp/three-example.json
```

## Finding labels by linear equations

[Linear equations for DS constructions](pdf/linear_lifts.pdf) and the [LaTeX source](tex/linear_lifts.tex) give a complete search on a prescribed graph of moves when each edge adds a binary vector. Every assignment of such increments is covered regardless of vector dimension. The number of graph vertices is unrestricted. A search failure on one graph does not settle other graphs.

The [solver](search/linear_lifts.py) finds a 256-row dimension-two class from a 16-vertex graph. Two copies yield a pseudocube on five paired inputs with 32,768 rows. The test compares the search with all subspaces for 120 small graphs and checks 218 lifts by explicit expansion.

```sh
python search/linear_lifts.py --test
python search/linear_lifts.py --example > /tmp/linear-example.json
python search/linear_lifts.py /tmp/linear-example.json --rows 10000
```

For a product, use the same graph with separate lists of silent edges. Page 6 gives the format. A search that hits the optional `--limit` reports an unknown result.

## A single shift on three inputs

[Pages 7–10 of the shifts note](pdf/independent_shifts.pdf#page=7) address one shift acting on three inputs while the other inputs stay fixed. More generally the three-input projection may be a disjoint union of perfect matchings, each with a common set of completions. A table of dimension at most a and minimum activity at least 2a−1 must then have a pseudocube on those three inputs. This excludes minimum activity three at dimension two. At dimension three it excludes minimum activity five when each line of the full table along any of those three inputs has at most two rows. Equation (2) on page 10 applies without this length restriction.

## A sharp obstruction for independent shifts

[Two independent shifts in a DS table](pdf/independent_shifts.pdf) and the [LaTeX source](tex/independent_shifts.tex) prove that a table of dimension at most three with independent cyclic shifts on two disjoint sets of at least two inputs each has **average activity below four in every nonempty subtable**. Other inputs can be stationary. This excludes the entire family as marginals for seven or eight inputs at dimensions three and three. The proof extends to Latin squares. Page 3 gives the weighted forest inequality without a symmetry assumption.

The [checker](search/independent_shifts.py) verifies the sharp example on eight inputs and the weighted inequality on 50 subtables. At modulus 10 the example has 4,700 rows, minimum activity three and dimension three. The average approaches four as the modulus grows.

```sh
python search/independent_shifts.py
```
For a full cyclic table with no stationary inputs use `FILE --split k --moduli m n` with a JSON list of rows. The first k entries of each row must be residues modulo m and the others residues modulo n.

## A finite realization theorem

[Finite diagrams for DS products](pdf/transition_diagrams.pdf) and the [LaTeX source](tex/transition_diagrams.tex) give an exact construction criterion using finitely many row types, slot permutations and partial maps on labels. The proof uses [Auinger, Bitterlich and Otto, Theorem 2.4 and Lemma 2.5](https://www2.mathematik.tu-darmstadt.de/~otto/papers/hrfinal25.pdf). A successful diagram yields a finite product witness without constructing the covering group. The theorem leaves the number of types and tokens unrestricted. At eight inputs neither side can record only which labels stay unchanged.

The [checker](search/transition_diagrams.py) recovers the five-input example from 64 types. It also checks the component algorithm against direct path searches on random partial diagrams.

```sh
python search/transition_diagrams.py --test
python search/transition_diagrams.py --example > /tmp/diagram.json
python search/transition_diagrams.py /tmp/diagram.json 3 3
```

For a proposed eight-input witness use `4 4`. A JSON diagram specifies positive counts `types`, `slots`, `sides` and an `edges` list. Each edge has the form `[from, to, permutation, maps]`. All indices start at zero. The entry `maps[h][i]` is the list of images of tokens 0,1,… on side h at source slot i. The mark is 0. Use -1 for an undefined image or omit trailing undefined images. Include just one orientation of each generator. The checker adds its inverse.

## Two pairs of slots and a private input

[Moving a label between two input slots](pdf/switch_graphs.pdf) and its [LaTeX source](tex/switch_graphs.tex) give a construction that turns any table satisfying the conditions on pages 6–7 into an eight-input witness. The dimension test is exact for this construction. The table still has to be found. The four-input starting table on page 9 works before adding the last input, but the cycle spaces prove it cannot be extended by any coloring.

The one-pair version gives a **32-row class of dimension two** whose square has a **512-row pseudocube on five inputs**. The 16-row starting table is the unique smallest one for that rule. The [checker](search/switch_graphs.py) verifies both examples and tests the projection equivalence independently on random tables.

```sh
python search/switch_graphs.py --test
```


## A square complex for six-input marginals

The [six-input note](pdf/six_input_cycles.pdf) and [LaTeX source](tex/six_input_cycles.tex) treat a possible eight-input witness with two private inputs on each side. In either six-input marginal, group the inputs as (p,a,b) and (q,c,d) with p,q private. **The two triple projections cannot both have at most two rows per line.** This holds for every grouping of the four shared inputs, for arbitrary alphabets and cycle lengths. A count on a product of two cycles forces an even collection of squares, hence dimension at least four.

[Page 7](pdf/six_input_cycles.pdf#page=7) gives a test for thicker projections. [Pages 8–12](pdf/six_input_cycles.pdf#page=8) treat simple pairs, short cycles under a local hypothesis and a directed graph test. The [checker](search/square_parity.py) can extract a parity certificate from a candidate in the input order above.

```sh
python search/square_parity.py --test
```


## A determinant for label symmetries

The [proof](pdf/orbit_determinant.pdf) and [LaTeX source](tex/orbit_determinant.tex) allow any number of row orbits and arbitrary label sets. Under permutations fixing all inputs, a finite table of dimension two with at least three moves per row has a row without an internal move. This applies to each participating marginal of a five-input product at dimensions two and two.

At dimension three and five moves per row, if every row in the largest orbits has an internal move, the signed incidence matrix between largest orbits and their full-size projections on triples must have determinant $+1$ or $-1$. No pair of inputs can distinguish all rows of any largest orbit. This rules out two-tag constructions of the [form on page 8](pdf/orbit_determinant.pdf#page=8) including some dependent tags. [Pages 10–12](pdf/orbit_determinant.pdf#page=10) give a matching criterion and a generalization to partitions requiring no group action. The unrestricted seven-versus-eight question remains open.

Run `python search/orbit_determinant.py --test` for the partition checks on the two five-input examples and small independent tests.


## A sharp construction with three shared inputs

The [eight-page proof](pdf/cycle_products.pdf) and [LaTeX source](tex/cycle_products.tex) give an infinite family of five-input product witnesses for two classes of dimension two. Each marginal is constant at one input. At the other three shared inputs, all pairs of labels occur. At size parameter 10 the two tables have 240 rows apiece and the full product core has 51,200 rows. The fraction retained tends to one as the parameter increases.

For any marginal dimensions $a,b\ge2$, exactly three positions with at least four joint symbols and two noninjective projections are enough for a witness of length $a+b+1$. This attains the lower bound on page 1 of the consolidated note. [Page 5 of the construction](pdf/cycle_products.pdf#page=5) gives a sufficient criterion for an eight-input witness. The [last three pages](pdf/cycle_products.pdf#page=6) prove that a direct extension to three or more independent cycles cannot satisfy the required activity at the target dimension.

```sh
python search/cycle_products.py
```

The program verifies the formulas on several sizes. It also checks every joint line directly for the 51,200-row example.


## An alphabet-independent symmetry obstruction

The [seven-page proof](pdf/orbit_bound.pdf) and [LaTeX source](tex/orbit_bound.tex) show that a finite row-transitive class of dimension at most three on at most eight inputs has at most four moves at every row. Symmetries may permute the inputs and apply separate bijections to their labels. In an eight-position product witness, each marginal row needs at least five moves. Thus at every row some input has moves only to rows in other symmetry orbits. This also excludes embedding such a marginal in a larger row-transitive class of dimension three on these inputs.

The first command checks the thirteen systems on [page 6](pdf/orbit_bound.pdf#page=6) with Python 3.10 or later. The other two commands reproduce the entire computation. The C++ program enumerates permutations of the inputs. The Python program checks all 150 surviving systems using label bijections, verifies their reductions to the thirteen examples, and confirms that none can give a table of dimension three. Both programs run on a single thread.

```sh
python search/orbit_labels.py
c++ -O3 -std=c++20 search/orbit_moves.cpp -o /tmp/orbit_moves
python search/orbit_labels.py /tmp/orbit_moves
```


## A two-tag construction

The [eight-page proof](pdf/two_tag_construction.pdf) and [LaTeX source](tex/two_tag_construction.tex) give an explicit solution to the local problem on pages 23, 24 and 28 of the consolidated note. The 186-row class uses two three-valued tags and three four-valued ordinary inputs. Its dimension is three, every ordinary move works, and every positive triple has both tag moves. Thirteen integers specify the construction.

A 3,720-row class on eight inputs obtained from these layers has dimension three. Its square shatters all six aligned ordinary inputs together with any of the four ordered tag pairs. Both factors vary at every retained input. The seven-input witnesses have 204,020 to 208,080 rows. The square has dimension exactly seven because in this particular joining rule fixing either tag confines the ordinary variation to three positions. Allowing extra ordinary positions at fixed tag values is the next construction problem.

A second [172-row example](pdf/two_tag_construction.pdf#page=7) gives at least four moves at every row. Seventy-five rows are forced in every nonempty subtable with that property. Eight of them project to a binary cube. This excludes every extension by one extra input with at least five moves per row and dimension three, even with arbitrarily many labels on that input. The consolidated note gives a test for any number of additional inputs.

```sh
python search/construct.py --test
python search/two_tag_construction.py --full
```

The Python checks need only the standard library. The second command also tests the 172- and 178-row variants and all five full product cores. The optional generator uses simulated annealing and a bit representation of four-valued lines. Run it with a single CPU thread. Its output is a sequence of improved assignments in JSON Lines format. The final assignment from the recorded GCC run gives the table in the note after renaming positive labels on the middle ordinary input by the cycle 1 to 2 to 3 to 1. Random-library implementations may produce different trajectories. The proof can be checked directly from the displayed table.

```sh
c++ -O3 -std=c++20 -march=native search/find_two_tag.cpp -o /tmp/find_two_tag
/tmp/find_two_tag > /tmp/tag_assignments.jsonl
```

## A lower bound of 2,560 rows

The [factor-four proof](pdf/volume_four.pdf) and [LaTeX source](tex/volume_four.tex) apply in arbitrary dimension and with arbitrary label alphabets. If the marginal DS dimensions sum to $s<d$, then $|W|\ge4\cdot2^d\,2^{d-s-1}$. On seven positions this gives at least 512 rows for two dimension-three classes. On eight positions the four-label theorem forces some joint alphabet of size $q\ge5$, so the bound is $512q\ge2{,}560$.

The proof tests even subsets inside the full product of the two marginal traces. It can therefore use rows absent from the chosen witness. Among 100,588 assignments on 9,577 projected triples, 4,516 assignments reach this step. The full check solves 13,632 binary linear systems and excludes all of them.

```sh
python search/parity_size.py
python search/parity_spectrum.py
c++ -O3 -std=c++20 search/volume_four.cpp -o /tmp/volume_four
python search/volume_four.py /tmp/volume_four --repeat
```

Omit `--repeat` to skip equivalent assignments in the last step. Both runs use the standard library only. The driver generates its own pair graphs and checks that the C++ enumeration reaches its final record. The [earlier bound](pdf/ds_product_witnesses.pdf#page=25) and `search/check_volume.py` remain available for comparison.


## The four-label theorem

The [13-page proof](pdf/four_label_bound.pdf) and [LaTeX source](tex/four_label_bound.tex) give a short route that uses no solver or proof archives. The [full research note](pdf/ds_product_witnesses.pdf#page=66) gives the alphabet argument, with the [new volume bound](pdf/volume_four.pdf) applied separately.

Run the following checks from this directory. Only the first is required. It uses Python 3.10 or later with the standard library. The second is an optional C++20 cross-check.

```sh
python search/four_label_bound.py
c++ -O3 -std=c++20 search/star_unions.cpp -o /tmp/ds-unions
/tmp/ds-unions
```

The [Python program](search/four_label_bound.py) verifies two binary cube facts and [eleven positive integer combinations](search/four_label_weights.json) using 925 inequalities. The [four-graph lemma](pdf/four_label_bound.pdf#page=5) proves the restriction on two active stars at arbitrary tag sizes. The [graph program](search/star_unions.cpp) tests it on tag sets of at most four vertices. It checks 484 final arrays with zero survivors. [A second implementation](search/two_stars.cpp) starts with the four individual graphs and reaches the same conclusion.

The earlier search archives are retained to reproduce the intermediate results. Their checks are independent of this short route. The [profile enumeration](search/normalize_profiles.py) records where each case was removed.

## Seven disjoint positions with one arbitrary alphabet

The [ten-page proof](pdf/seven_disjoint.pdf) and [LaTeX source](tex/seven_disjoint.tex) show that at most six positions can use only the symbols \((0,*),(1,*),(*,0),(*,1)\) up to relabeling. Even if the eighth position has arbitrarily many symbols, seven positions of this form are impossible. This excludes a construction that attempts to store every additional choice at a single exceptional input.

Deleting the eighth position leaves a set of possible labels above each sign pattern. Different sets on adjacent patterns force extra moves through stars. The [Python checker](search/seven_disjoint.py) verifies the four-bit inequality and a [positive integer combination](search/seven_disjoint_weights.json) of 97 counting inequalities. The second command removes symmetry reduction, testing 65,534 sets and 1,048,544 choices of forced directions. Both commands use only the standard library.

~~~sh
python search/seven_disjoint.py
python search/seven_disjoint.py --all-masks
~~~


## The sharp size bound for parity

The [eight-page proof](pdf/parity_size.pdf) and [LaTeX source](tex/parity_size.tex) give a separate result for arbitrary pseudocubes. If there is no nonempty subset with even cardinality on every line, at least \((43/16)2^d\) rows are necessary. A 43-row example attains the bound at \(d=4\). Below \(3\cdot2^d\), removing binary positions leaves four possible pairs of dimension and row count. They are \((4,43),(4,46),(5,93),(5,95)\). Every remaining position is ternary.

The consequence for products is on [pages 7 and 8](pdf/parity_size.pdf#page=7). At a joint symbol \(p=(u,v)\), suppose every alternative agrees either with one fixed first label \(x\ne u\) or one fixed second label \(y\ne v\). When the product dimension exceeds the sum of the two marginal bounds on the displayed witness, the slice at that symbol costs at least three times its binary minimum. In particular every symbol in a binary square has this property. The 43-row example itself gives no superadditivity.

The [size checker](search/parity_size.py) proves the sharp bound on its own. Its optional second run omits one symmetry reduction. The [classification checker](search/parity_spectrum.py) additionally verifies the list, uniqueness at the minimum and the level bounds used in the proof. All three commands use Python 3.10 or later with the standard library.

~~~sh
python search/parity_size.py
python search/parity_size.py --all-pairs
python search/parity_spectrum.py
~~~


## Latest reductions

An injective marginal projection already distinguishes all joint labels at that input. One can replace the opposite labels by a constant and preserve the witness. At most two inputs can be injective into either factor. In general, if the product witnesses \(d>s\) inputs with the marginal dimensions summing to at most \(s\), at least \(d-s+2\) inputs have at least four joint symbols and neither marginal projection there is injective. [Proof, pp. 1–2 and 20](pdf/ds_product_witnesses.pdf#page=1)

The first three columns count local profiles up to permutations of inputs, local labels and simultaneous exchange of factors. The last three count distinct images after erasing all redundant labels. If several erasures are possible, every one has to pass. The [last 17 profiles](search/reduced17.json) are an intermediate list. Sixteen have two constants in one marginal. The last has a square, five disjoint positions and two pure quaternary positions on opposite sides.

| Step | 6 quaternary | 7 | 8 | Reduced 6 | Reduced 7 | Reduced 8 |
|---|---:|---:|---:|---:|---:|---:|
| Erasures and earlier tests | 854 | 4,068 | 5,455 | 318 | 722 | 797 |
| No two injective ternary inputs in one factor | 596 | 4,068 | 5,455 | 214 | 722 | 797 |
| Also exclude four ternary and two binary marginal inputs | 489 | 3,512 | 5,042 | 185 | 649 | 753 |
| Also exclude three nonbinary and four binary marginal inputs | 448 | 3,154 | 4,480 | 154 | 544 | 673 |
| Also exclude two ternary tags with private labels and five bits | 448 | 3,119 | 4,370 | 154 | 519 | 603 |
| Also exclude the last shapes with three nonbinary inputs | 448 | 3,119 | 4,340 | 154 | 519 | 598 |
| Also exclude four nonbinary positions with one ternary and two bits | 340 | 2,303 | 3,305 | 140 | 471 | 558 |
| Also exclude disjoint doubled pairs at every input | 340 | 2,303 | 3,304 | 140 | 471 | 557 |
| Also exclude seven disjoint doubled pairs with a binary square | 340 | 2,303 | 3,303 | 140 | 471 | 556 |
| Also exclude four nonbinary positions and three bits | 286 | 1,899 | 2,696 | 102 | 355 | 468 |
| Also apply the sign and support inequalities | 271 | 1,766 | 2,602 | 87 | 319 | 445 |
| Also exclude six disjoint doubled pairs and two constants on one side | 271 | 1,763 | 2,596 | 87 | 318 | 444 |
| Also require two private levels of a ternary marginal to have the same partner | 12 | 32 | 39 | 4 | 7 | 6 |
| Also exclude two constants in one marginal | 0 | 0 | 3 | 0 | 0 | 1 |
| Final paired count | 0 | 0 | 0 | 0 | 0 | 0 |

- In a witness on \(2a+b-1\) positions at marginal dimensions at most \(a,b\), with \(a\ge 2\), two private levels of a ternary first marginal must have the same partner label. The proof compares the deletion losses of two slices with the number of residual rows missing at the third level. This rules out 832 of 849 reduced four-label profiles, including every position with intersecting doubled pairs or a binary and a ternary marginal. [Proof, pp. 66–67](pdf/ds_product_witnesses.pdf#page=66)
- Six disjoint doubled pairs with two constant positions in one factor are impossible whenever the product of the other two alphabet sizes, each decreased by one, is at most nine. At a row with five moves the cycles at different partner patterns must be linearly independent. This limits how many supports can contain such rows. The last arithmetic step combines 61 inequalities. [Proof, pp. 62–65](pdf/ds_product_witnesses.pdf#page=62) · [Python checker](search/six_disjoint.py) · [Integer weights](search/six_disjoint_certificate.json)
- Eight positions cannot consist entirely of disjoint doubled pairs and binary squares, in any combination. The proof also gives 14 tests on one marginal at a time. Removing duplicated tests and applying each allowed erasure leaves 851 profiles. The 17 certificates use positive integer multiples of 1,567 inequalities in total. [Proof, pp. 57–61](pdf/ds_product_witnesses.pdf#page=57) · [Standalone Python checker](search/sign_counts.py) · [Integer certificates](search/sign_certificates.json)
- Under the four-label cap, any factor with exactly four nonbinary positions must use all four remaining positions as bits. The three-bit result uses 1,902 unions of ordinary words. A direct grid check handles 3,781 of the 3,804 budgets and separate refutations handle the remaining 23. A second archive covers the 18 ternary grids even without mandatory moves on either grid axis. [Proof, pp. 54–56](pdf/ds_product_witnesses.pdf#page=54) · [Grid checker](search/mixed_three.cpp) · [Proof verifier](search/mixed_three.py) · [Relaxed formulas](search/mixed_three_relaxed_proofs.json) · [Relaxed proofs](https://github.com/NikoLaFerrari/slt_direct_sums/releases/download/proofs-2026-12-26/mixed_three_relaxed_proofs.tar.xz)
- Seven disjoint doubled pairs together with one binary square are impossible. The proof bounds the size and number of moves in the intersection of the two bit slices. [Proof, pp. 51–53](pdf/ds_product_witnesses.pdf#page=51)
- When both ternary projections double disjoint pairs at all eight inputs, rows with five moves force full binary cubes in the other factor. Counting how many rows these cubes need as neighbors contradicts a dimension bound. The closest case requires at least 336 incidences and allows at most 335. [Proof, pp. 47–50](pdf/ds_product_witnesses.pdf#page=47) · [Short integer check](search/check_disjoint.py)
- With four nonbinary positions and two bits, even a single ternary position is impossible. The other three alphabet sizes are arbitrary. A count using cycle spaces on pairs that include the ternary position reduces the proof to six local unions. Four follow from integer weights and two from a small grid search. [Proof, pp. 44–46](pdf/ds_product_witnesses.pdf#page=44) · [Standalone integer checker](search/mixed_two.cpp)
- The unrestricted four-position theorem uses all three tags together. Counting shattered pairs and triples limits the sum of the three alphabet sizes to ten. A sharper inequality on three-by-three grids rules out both remaining size patterns, (3,3,3) and (3,3,4). The verification checks 9,062 unions and 51,180,414 possible layers by integer arithmetic. It is independent of the earlier SAT cases. [Proof, pp. 38–43](pdf/ds_product_witnesses.pdf#page=38) · [Checker](search/five_bit_charge.cpp) · [Prices](search/five_bit_prices.txt) · [Sharp local example](search/check_charge_example.py)
- With exactly three nonbinary positions in one marginal, all five other positions must have two labels in that marginal. The opposite factor cannot be injective at any position. This restriction allows unrestricted tag alphabets. Of the 65,535 nonempty four-bit sets, the only eight surviving one-triple candidates are faces, which the forest argument excludes. [Proof, pp. 29–30](pdf/ds_product_witnesses.pdf#page=29) · [Python checker](search/check_four_bits.py)
- With five bits and three nonbinary tags, the dimension is at least four if two tags have three labels and require a move at two specified labels. The other tag has no alphabet cap. The enumeration gives 777 possible sets for the least expensive tag value. Of these, 774 are excluded locally. Two need six extension checks, and the last shape fails in every one of 2,421,824 candidate triples. [Proof, pp. 31–33](pdf/ds_product_witnesses.pdf#page=31) · [Enumeration](search/five_bit_planes.cpp) · [Formulas](search/five_bit_search.py) · [Manifest](search/five_bit_proofs.json) · [Proofs](https://github.com/NikoLaFerrari/slt_direct_sums/releases/download/proofs-2026-12-26/five_bit_proofs.tar.xz)
- The remaining three-tag case has two injective quaternary tags and one ternary tag. At two different values of a tag, the other tag pairs shattering a given pair of bits overlap at most once. This restricts the two values together. The 154 refutations use this comparison and the same five-bit enumeration. [Proof, p. 34](pdf/ds_product_witnesses.pdf#page=34) · [Manifest](search/five_bit_quaternary_proofs.json) · [Proofs](https://github.com/NikoLaFerrari/slt_direct_sums/releases/download/proofs-2026-12-26/five_bit_quaternary_proofs.tar.xz)
- Without a cap on joint labels, a marginal with three nonbinary inputs still needs at least two with four or more marginal labels. The proof removes the private-label assumptions from the earlier ternary test. The 873 refutations handle the local exclusions and most extensions. Pairwise intersection and deletion leave only six triples of label sets to test directly, and all fail. [Proof, pp. 35–37](pdf/ds_product_witnesses.pdf#page=35) · [Enumeration](search/five_bit_axes.cpp) · [Formulas](search/five_bit_ternary.py) · [Manifest](search/five_bit_ternary_proofs.json) · [Proofs](https://github.com/NikoLaFerrari/slt_direct_sums/releases/download/proofs-2026-12-26/five_bit_ternary_proofs.tar.xz)
- The five remaining shapes with a pure ternary pair split into 25 cases. The new archive contains a checked refutation for each. The 25 formulas have 4,069,567 variables and 43,337,900 clauses altogether. [Proof, p. 21](pdf/ds_product_witnesses.pdf#page=21) · [Manifest](search/ternary_pair_proofs.json) · [Proofs](https://github.com/NikoLaFerrari/slt_direct_sums/releases/download/proofs-2026-12-26/ternary_pair_proofs.tar.xz)
- A marginal with exactly four ternary and two binary nonconstant inputs cannot meet both the required moves and the rank bound. Four further refutations cover the normalized cases. [Proof, p. 22](pdf/ds_product_witnesses.pdf#page=22) · [Generator](search/six_marginal.py) · [Manifest](search/six_marginal_proofs.json) · [Proofs](https://github.com/NikoLaFerrari/slt_direct_sums/releases/download/proofs-2026-12-26/six_marginal_proofs.tar.xz)
- Consider a construction with six ordinary inputs and two arbitrary tags where each marginal row differs from reference labels at most three times on the ordinary inputs. Every realized triple of differences needs an ordinary input with four or more marginal labels. In addition, all three inputs of a realized triple need at least three labels. Every tag cycle must have two layers with different sets of positive triples. These last two restrictions allow arbitrary alphabets. [Counting and path arguments, p. 28](pdf/ds_product_witnesses.pdf#page=28) The tag enumeration gives the same answer with or without symmetry reduction. [Proof, pp. 23–24](pdf/ds_product_witnesses.pdf#page=23) · [C++ checker](search/check_two_tags.cpp)
- For any \(d>s\), a product witness has at least \(\frac72\,2^d 2^{d-s-1}\) rows. The induction uses a parity constraint on moves at a fixed joint label and enumerates three-input projections with a strict limit of 28 cells. There are 54,465 projections after the component tests and 38 after assigning compatible tables. They all give an even subset, which is impossible. Retaining equivalent layer multisets gives 182,751 projections and 69 after assigning tables. [Proof, pp. 25–27](pdf/ds_product_witnesses.pdf#page=25) · [Python checker](search/check_volume.py)

## Earlier steps in the reduction

A profile specifies both marginal labels for each allowed joint symbol at each input. A witness additionally selects actual joint rows and supplies a neighbor at each input of each row. The count identifies input permutations, local label permutations and simultaneous exchange of factors. The rows give successive necessary conditions.

| Filter | 4 quaternary inputs | 5 | 6 | 7 | 8 | Total with joint alphabets at most four |
|---|---:|---:|---:|---:|---:|---:|
| Previous one-factor test | 259 | 2,024 | 7,556 | 14,761 | 14,805 | 39,405 |
| Three injective ternary inputs excluded | 98 | 1,219 | 7,556 | 14,761 | 14,805 | 38,439 |
| Three quaternary marginal shapes excluded | 30 | 1,061 | 7,390 | 14,761 | 14,805 | 38,047 |
| Two-binary marginal shape TTBB excluded | 16 | 1,010 | 7,339 | 14,761 | 14,805 | 37,931 |
| TTTB, TTTT, larger Q shapes and TBBBB excluded | 0 | 301 | 3,631 | 14,761 | 14,805 | 33,498 |
| TTTBB and TTBBB excluded | 0 | 125 | 3,375 | 14,761 | 14,805 | 33,066 |
| TTTTB excluded | 0 | 42 | 3,242 | 14,761 | 14,805 | 32,850 |
| TTTTT excluded | 0 | 0 | 3,171 | 14,761 | 14,805 | 32,737 |
| Six-residual TBBBBB excluded | **0** | **0** | **3,063** | 14,761 | 14,805 | **32,629** |

The three-ternary theorem applies even if some of the other five joint alphabets have more than four symbols. Its proof uses Wang's three-active-binary exclusion, a finite ternary parity fact and the equality case of the minimum-degree cube bound. The quaternary exclusions apply whenever a marginal has the stated shape. The profile counter also uses them in the five- and six-quaternary columns.

In the 98-profile batch, each factor sees exactly two pure ternary inputs, two constants and four nonconstant residual inputs. On a residual input, T denotes fiber sizes (1,1,2), B denotes (2,2), and Q denotes an injective projection (1,1,1,1). The six possible shapes were TTTT, TTTB, TTBB, TTTQ, TTBQ and TBBQ. Pages 7–10 prove the exclusion of all three shapes containing Q. Page 8 establishes the full nine-pair support for each remaining marginal. Page 11 excludes TTBB on full nine-edge support by an independently verified SAT proof. Pages 3–4 give an elementary intermediate bound of 1,280 witness rows, or 1,600 if any input takes five joint values. [Research note](pdf/ds_product_witnesses.pdf)

Of the historical sixteen, seven used TTTB on both sides, four paired TTTB with TTTT and five used TTTT on both sides. Fixing the binary input of TTTB leaves a cheap three-ternary slice. Among 17,905 supports meeting its activity and boundary restrictions, each forces a product of two cycles in a four-input projection. In TTTT the corresponding four-input support search leaves 19,097 after the containment test. None has enough exceptional lines with three central moves. [Proof, pp. 13–14](pdf/ds_product_witnesses.pdf#page=13) · [Exhaustive verifier](search/check_residual_supports.cpp)

In the five-quaternary regime a marginal with two pure ternary inputs always exists. If it also has an injective quaternary input, slices on these three inputs are pseudocubes in a three-by-three-by-four box. Their cycle costs force a small support on the other inputs. A counting proof excludes every case with a nonbinary residual input. A cube orbit enumeration and four checked refutations exclude the all-binary cases. [Proof, pp. 15–16](pdf/ds_product_witnesses.pdf#page=15) · [Orbit verifier](search/binary_supports.py)

For marginals with five residual T or B inputs, deleting a projected pair of residual labels and peeling tells us when a whole pure graph must project over that pair. Forced pairs must form a forest. On a single cut at most four contexts can force the same two levels to share a pure cycle. These observations exclude TBBBB, TTTBB, TTBBB and TTTTB. For the final TTTTT case there are six exhaustive formulas. One assumes all private lines have an even certificate. The others fix the largest number of private labels in the context of an exceptional line, from zero to four. [Proof, pp. 17–18](pdf/ds_product_witnesses.pdf#page=17) · [Support formula](search/residual_relaxation.py) · [Cut constraints](search/cut_caps.py)

The central counting argument uses the even subspace of each slice. At marginal dimension three, even vectors on three chosen inputs, placed over distinct complementary tuples, must be independent when summed on the chosen inputs. For two chosen inputs, the sum plus the one-coordinate marginal sums must determine all slice vectors. This yields a second upper bound on the same witness. In TBBQ the four binary corners would require at least 16 independent three-input even vectors in a space of dimension 12. The local calculation behind this contradiction also has a short direct exhaustive verifier. [Proof and LaTeX source](tex/ds_product_witnesses.tex) · [Local verifier](search/check_line_prisms.py)

## What the computations establish

- The profile generator reproduced the historical 259 and the intermediate 98 byte for byte. It exhausts the allowed local tables in the stated alphabet range.
- The ternary parity test covers 21,739 pseudocubes. In the 3 by 3 by 4 box the independent layer enumeration finds nine unordered exceptional layer families, one orbit and 216 labeled versions. Each exceptional witness has 24 rows. The reported count and example also appear in the earlier parity work. [Prior enumeration](https://ideosphere.ai/papers/pardim-pseudocube)
- Six seven-edge marginal formulas and four eight-edge formulas have archived DRAT proofs. Each formula is a necessary condition for a witness. CaDiCaL 2.2.1 returned UNSAT, and drat-trim accepted every proof against a freshly regenerated formula. This covers TTTT, TTTB and TTBB at both seven and eight edges. An eleventh proof excludes TTBB even with full nine-edge support. Its unrestricted binary-square cap is nine. The generated formula has 7,878 variables and 32,016 clauses, and its original independent verification took 103.5 seconds. The fourth eight-edge certificate, for TBBQ, is redundant after the counting proof.
- The second proof archive contains fifteen refutations. Four decide binary orbits, nine cover whole marginal shapes or exhaustive cases, and two exclude individual supports that passed the weaker tests. The manifest identifies the generator options, formula sizes, and digests for every proof. [Manifest](search/support_proofs.json) · [Verified proof archive](https://github.com/NikoLaFerrari/slt_direct_sums/releases/download/proofs-2026-12-26/support_proofs.tar.xz)
- On 45 tiny joint instances, the exact encoding agreed with direct enumeration of every nonempty row subset, with 18 satisfiable and 27 unsatisfiable cases. For the 18 positive cases the decoded rows also passed the independent directional-neighbor and dimension checks.
- Exact joint searches on all 98 profiles received 12 solver seconds each and all returned UNKNOWN. Repeating all 30 profiles then left by the quaternary exclusions with the two-input chain filters and a 24-second budget also returned 30 UNKNOWN outcomes. Each formula had 20,736 possible joint rows. The targeted marginal searches on full nine-edge support also tested connected even certificates and slice-dimension bounds in TTTT, TTTB and TTBB for 90 solver seconds each. All three returned UNKNOWN. Several weaker full-support formulas had satisfying assignments whose four-input marginal projections contained pseudocubes. They give no eight-input example.
- The machine used an Intel Core Ultra 7 155H and about 31 GiB of RAM. A solver time limit applies to each instance and excludes generating its CNF. The JSON files preserve the search budgets and outcomes. Only an independently checked witness or a proof is counted as a decision.

## Reproducing the results

Use Python 3.11 or later. The Python enumerations use its standard library. The direct mask enumerations use a C++20 compiler supporting the 128-bit unsigned integer type, such as GCC or Clang. The SAT commands use CaDiCaL and drat-trim. The proof archive contains binary DRAT files, and the manifest records the expected CNF and proof digests. The replay script generates one formula at a time and compares it byte for byte by digest before checking. [CaDiCaL source](https://github.com/arminbiere/cadical/releases/tag/rel-2.2.1) · [drat-trim source](https://github.com/marijnheule/drat-trim)

From the project directory, with a new filename for the export:

```sh
c++ -O3 -std=c++20 search/mixed_three.cpp -o /tmp/slt-mixed-three
/tmp/slt-mixed-three search/mixed_three_prices.txt > /tmp/slt-mixed-three.txt
python search/mixed_three.py /tmp/slt-mixed-three.txt /path/to/drat-trim
python search/mixed_three.py /tmp/slt-mixed-three.txt /path/to/drat-trim --relaxed
python search/check_disjoint.py
c++ -O3 -std=c++20 search/mixed_two.cpp -o /tmp/slt-mixed-two
/tmp/slt-mixed-two
c++ -O3 -std=c++20 -pthread search/five_bit_charge.cpp -o /tmp/slt-charge
/tmp/slt-charge search/five_bit_prices.txt 6
python search/check_charge_example.py
python search/check_four_bits.py
c++ -O3 -std=c++20 search/five_bit_planes.cpp -o /tmp/slt-planes
/tmp/slt-planes > /tmp/slt-planes.txt
python search/five_bit_search.py /tmp/slt-planes.txt /path/to/drat-trim
python search/five_bit_search.py /tmp/slt-planes.txt /path/to/drat-trim --two-quaternary
c++ -O3 -std=c++20 search/five_bit_axes.cpp -o /tmp/slt-axes
/tmp/slt-axes
python search/five_bit_ternary.py /tmp/slt-planes.txt /path/to/drat-trim
python search/check_volume.py
python search/check_volume.py --all-layers
python search/sign_counts.py
python search/six_disjoint.py
python search/normalize_profiles.py
c++ -std=c++20 -O3 search/check_two_tags.cpp -o /tmp/slt-two-tags
/tmp/slt-two-tags
/tmp/slt-two-tags --no-symmetry
python search/replay_support_proofs.py /path/to/drat-trim --ternary-pair
python search/replay_support_proofs.py /path/to/drat-trim --six-marginal
python check_profiles.py --export-frontier new3063.json --export-sixteen new16.json
cmp new3063.json search/profiles3063.json
cmp new16.json search/profiles16.json
c++ -std=c++20 -O3 search/check_binary_half.cpp -o /tmp/slt-binary-half
/tmp/slt-binary-half
c++ -std=c++20 -O3 search/check_residual_supports.cpp -o /tmp/slt-residual-check
/tmp/slt-residual-check
python search/binary_supports.py
python search/replay_support_proofs.py /path/to/drat-trim
python search/replay_support_proofs.py /path/to/drat-trim --six-inputs
python search/box_parity.py
python search/check_line_prisms.py
python search/ternary_lines.py
python search/density.py search/density_example.json
python search/check_controls.py /path/to/cadical
python search/replay_proofs.py /path/to/drat-trim
```

The earlier joint searches and their time limits are recorded in the [98-profile ledger](search/joint98_results.json) and the [30-profile ledger](search/joint30_results.json). The 16-, 30-, 98- and 259-profile exports remain reproducible with `--export-sixteen`, `--export-q-free`, `--export-surviving` and `--export-smallest`, respectively.

## What closed the TTBB case

The two binary inputs divide this marginal into four corners. For every fixed tuple on the four ternary inputs, the occupied binary corners form an empty set, an adjacent pair, three corners or all four. An isolated corner would leave both binary directions inactive at that row. The tuples occurring at all four corners form a class of dimension at most one, since a two-input witness there extends by both binary inputs. Their total number is at most nine. A tuple missing a direction in the four-ternary projection must occur at every binary corner. This supplies both a valid bound and a normalized starting row for the full marginal check on page 11.

For a four-input projection containing a binary input, the two slices must have a common three-input pseudocube to produce dimension four. Every three-input pseudocube on these ternary or smaller alphabets contains an even subset. The remaining four-ternary projection is checked by exact peeling. The cap-nine formula is unsatisfiable and is included in the eleven-proof archive.

```sh
python search/pure_support.py TTBB 511 ttbb.cnf --strengthen --binary-cap 9
/path/to/cadical -t 180 ttbb.cnf ttbb.drat
```

## The earlier 3,063-profile search

The intermediate [3,063 profiles](search/profiles3063.json) fall into four groups according to the counts of injective ternary inputs on the two sides. There are 1,880 of type (1,1), 570 of type (1,2), 507 of type (0,2) and 106 of type (2,2). Thus 1,183 admit the two-pure-ternary-input method. On such a side all six residual inputs are nonconstant and of type T or B. The remaining shapes TTBBBB, TTTBBB, TTTTBB, TTTTTB and TTTTTT occur in 207, 297, 330, 270 and 139 profiles, respectively. A profile can have two such marginal types, so these counts overlap.

The first support probes use the projected budgets and cut caps, with an 80-second per-instance solver budget. The TBBBBB and TTBBBB formulas admit supports of 32 and 36 contexts, respectively. Their projected-pair deletions pass an independent implementation. Directly peeling their four-input residual projections exhibits a 16-row pseudocube in each case. Each support therefore already violates the marginal rank bound before assigning the pure labels. Both exact filling refutations also verify. [Probe ledger](search/six_probes.json) · [32-context support](search/six_TBBBBB_support.json) · [36-context support](search/six_TTBBBB_support.json)

Adding the exact residual rank test to the support model excludes **all TBBBBB supports**, removing 108 six-quaternary profiles. The other four mixed T/B shapes returned UNKNOWN within 60–80 seconds in this model. The six-T shape admitted a 47-context support. Independent peeling finds pseudocubes in two of its three-input projections and none of its fifteen four-input projections. Its residual rank is exactly three. The full row-filling formula timed out after 90 seconds. A smaller formula that counts actual three-input even indicators on each cut refutes it. For each cut every particular nonzero array may occur at only one complementary context, and the total slice dimension is at most eight. This refutation settles that support. [47 contexts](search/six_TTTTTT_support.json) · [Line-space verifier](search/fill_line_spaces.py) · [Four six-residual proofs](search/six_proofs.json)

All proof bundles regenerate their own formulas before replay. To test the weak support, the whole-shape TBBBBB exclusion, and the 47-context obstruction separately, use the following generators.

```sh
python search/projected_forcing.py TBBBBB search/six_TBBBBB_support.json
python search/residual_relaxation.py TBBBBB /tmp/slt-six.cnf --project-cost --cut-caps --residual-rank
python search/fill_line_spaces.py TTTTTT search/six_TTTTTT_support.json /tmp/slt-lines.cnf
python search/replay_support_proofs.py /path/to/drat-trim --six-inputs
```

Page 19 proves the slice bound for any number of dimensions above the number of distinguished inputs. In 1,774 of the 1,880 (1,1) profiles, at least one side has an injective ternary–quaternary pair. Its pure cycle space has dimension six. The other 106 have only one injective input per side. In that case at most two complementary contexts can carry a pure-label pair across all four corners of a fixed residual rectangle. An exact one-pure-ternary marginal generator includes this constraint. The five six-residual shapes tested with it each returned UNKNOWN at 50 seconds. [One-pure-input model](search/single_pure.py) · [Research note, p. 19](pdf/ds_product_witnesses.pdf#page=19)

All five of the two-pure shapes from this batch are now excluded by the 25-case verification on page 21. The four-label theorem covers this entire batch. Any construction must now use a larger joint alphabet somewhere.

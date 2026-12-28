# Machine-checked product theorems

The [new audit directory](audit/README.md) contains additional proofs with pinned mathlib3. They cover the [discrete theorem](audit/AtomicConclusion.lean) for Q1 including infinite supports, the [exact nested table](audit/FirstTheorem.lean), [finite perturbation](audit/TransferTheorem.lean) and sparse bounds for Q2, the [Q3 square test and exact error thresholds](audit/ProfileTheorem.lean), the [Q3 equivalence](audit/DiscreteTheorem.lean) between equal curves, agreement at the first two sample sizes and a structural condition across regimes for all discrete laws, and the [classifier theorems](audit/GraphTheorem.lean) for graph dimension, including the sharpened finite projection bound. See the [theorem statements and checker transcript](../research/headline-lean.log). The original development below continues to use the core library alone.

[AllProducts.lean](AllProducts.lean) contains `ds.all_products`. For each positive dimension d, **one countable class U_d** works for every finite product, even with partners of other dimensions. Every extremal power forces all shorter positive powers to be extremal, so one finite class suffices up to any fixed multiplicity. The final conjunct checks the reduction for partial classes of positive dimensions with fully defined traces, including attainment. See page 11 of [the general paper](../pdf/many_ds_products.pdf).

[PartialEdges.lean](PartialEdges.lean) adds `ds.partial_family.edges`. Under the same fully defined trace convention the proof checks deletion of any collection of zero-dimensional factors with a defined entry, the obstruction if an entire factor is undefined, and the precise tests for dimension zero and unbounded dimension. In particular a finite nonempty product is unbounded exactly when all factors have a defined entry and at least one is unbounded. It also distinguishes a class with no hypotheses, which lacks even the empty trace in this model.

[Many.lean](Many.lean) contains the general result `ds.many`. For a nonempty finite set of factors of prescribed positive ordinary DS dimensions dⱼ, put kⱼ = dⱼ−1, S = ∑ kⱼ and K = max kⱼ. With r factors the attainable dimensions are exactly **max(K+1, S) through r+2S−K**. The bounds hold for arbitrary total function classes. Every value is attained by finite classes. Equal marginal dimensions can use identical factors at the upper endpoint. Thus for each r a power can attain **(2d−1)r−(d−1)** at marginal dimension d.

[Spectrum.lean](Spectrum.lean) contains the combined theorem `ds.main`. For positive marginal dimensions A and B the possible product dimensions are exactly the integers from **max(A,B,A+B−2)** through **A+B+min(A,B)−1**. The bounds apply to arbitrary families of total functions, and all values in the interval have finite examples. [Maximum.lean](Maximum.lean) packages the sharp upper bound and its attainment in `ds.maximum`.

[SharpSquare.lean](SharpSquare.lean) proves **M(3,3) = 8** in `ds.sharp_eight`. Every pair of classes with marginal dimensions at most three has product dimension at most eight. A single finite class on eight inputs of dimension exactly three attains this bound in its square. `ds.sharp_square` proves exact square dimension 3k+2 is attainable at dimension k+1 for all natural k. The upper bound for arbitrary pairs of positive dimensions is `ds.product_upper`, following Wang's argument.

[Square.lean](Square.lean) proves `ds.square_witness`. For every natural number k there is a nonempty finite class on 3k+2 inputs of ordinary DS dimension exactly k+1 whose square shatters 3k+2 inputs. The class has a constant input. In particular `ds.eight_witness` takes k equal to two. The proof constructs a family for every k without reading any witness files. The explicit examples in the search directory are separate.

## Review the statement

[Dimension.lean](Dimension.lean) defines the product of two families of total functions and ordinary DS dimension. A family indexes functions by an arbitrary type. Different indices may name equal functions. A witness has a finite type of positions D of the indicated size and a nonempty finite type of rows R. A move changes the specified entry and keeps all other entries unchanged. The requirement of one such move at every row and position forces the input map to be injective, as shown by `cube.injective`. Removing duplicate rows from its image preserves every move. Conversely one may choose a representative function for each row in a finite pseudocube.

[Tensor.lean](Tensor.lean) defines the product of arbitrarily many factors. The function, domain and label types may depend on the factor. The parameter s identifies a largest factor, and l lists all other factors exactly once as specified by `covers s l`. Thus r is the length of l plus one. The term `many_max k s l` is kₛ+1 plus the sum of 2kⱼ+1 over l. The lower endpoint `many_min k s l` is the larger of kₛ+1 and the sum of kⱼ over all factors. The predicate `attained` in [Top.lean](Top.lean) uses finite nonempty families and requires the exact marginal and product dimensions. The last conjunct of `ds.many` states the power result explicitly, with a choice of class for each finite number of factors.

The variables a and b in `ds.spectrum` are one less than the marginal dimensions. Thus `low a b` is the maximum of a+1, b+1 and a+b. The upper endpoint `high a b` is (a+1)+(b+1)+min(a,b). The predicate `attain` in [Maximum.lean](Maximum.lean) requires both classes, domains and alphabets to be finite, and both classes and domains to be nonempty.

[Imitates.lean](Imitates.lean) defines `simulates G F` by requiring that G can realize the equality pattern in each column of every finite trace of F. This property is preserved by products. [Matrices.lean](Matrices.lean) constructs the class `universal d` from all finite tables of dimension at most d, using Boolean vectors to encode equality patterns. Countability means that the input, label and function index types each admit an injection into the natural numbers. [Partial.lean](Partial.lean) equips a family with a support predicate. Its shattering relation requires every retained row to be defined at every chosen input. Values outside the support are ignored. The product predicate requires all corresponding entries to be defined.

## Higher ranks

[RankUpper.lean](RankUpper.lean) contains `ds.rank_upper`. For positive ranks k and ℓ with q ≥ kℓ it proves DS_q(F ⊗ G)+1 ≤ (DS_k(F)+1)(DS_ℓ(G)+1), including the explicit dimension-one upper bound of three. [Rank.lean](Rank.lean) requires at least k+1 distinct labels on every nonempty line of a rank-k witness. [ThinBlocks.lean](ThinBlocks.lean) carries out the sequential restrictions on groups of positions. The higher-rank constructions and the iteration to more factors in [the paper](../pdf/cross_rank_ds.pdf) have separate written proofs.

## Compression widths

[Compression.lean](Compression.lean) contains `ds.compression_products`, the product laws for B and β in [Product bounds for list compression](../pdf/compression_products.pdf). It proves the inequality β ≤ B, the transfer at bounded sample sizes with a common record budget, β(F ⊗ G) = β(F)β(G), and the bounds max(B(F)β(G), β(F)B(G)) ≤ B(F ⊗ G) ≤ B(F)B(G). The implication from PAC list width, the quantitative DS comparison, growth rates and the constructions for sharpness are separate written proofs.

Each possible record belongs to a type A, with input given by a map f from A to X. For the usual model take A = X × Y with f the first projection. A sample is a list of records. The admissibility predicate is closed under taking subsamples, reordering and repeating observations. The definition `realizable` gives this property for arbitrary partial classes by specifying which records each concept supports. A sample of length at most n tests exactly the same decoder constraints as a sample with at most n distinct records, since retained records can be repeated and reordered.

The predicate `compress` in [Receivers.lean](Receivers.lean) gives a decoder a finite list of possible states and an ordered sequence of at most d actual records. Its output is a predicate on records. The width counts possible distinct records per input. The definition `bounded` in [ListProducts.lean](ListProducts.lean) corresponds to B. The variant `per_cap` corresponds to β with d chosen before the sample bound and the finite decoder state set chosen after it. A positive width is represented by a successor so that failure at the previous width is stated without truncated subtraction. The theorem includes implication forms applying also when a width is infinite.

## The projection criterion for compression

[CompressionProfile.lean](CompressionProfile.lean) contains `ds.compression_profile`, the necessary condition in [All compression widths of independent products](../pdf/all_widths.pdf). The position set I is finite. Each position may have its own record type, input map and admissible sample lists. The base assumption supplies one record per position whose repetitions are allowed. The function b gives the least compression width of every subproduct. The theorem proves monotonicity, width one on the empty product and a finite downset witness for each subproduct. In [WordBounds.lean](WordBounds.lean), `within` bounds a projected set by covering it with a list of the stated length. Projection retains the specified positions and puts zero in the others. Letters are numbered starting at zero. The proof uses elementary two-letter shifts and minimizes the total sum of the letters.

[HiddenCount.lean](HiddenCount.lean) contains `ds.hidden_count`, Theorem 3 in the same paper. The set W indexes distinct observed words. A mark of type U can contain information about additional positions outside I. Its visible letters on I are given by y. The assignment x supplies a mark for each position of each word. The test in [Cuts.lean](Cuts.lean) excludes a full binary rectangle for all disjoint predicates on marks. The list D must contain the blank word and all restrictions of marks to any subset of I, with omitted entries reset to zero. Taking D to list the projection of a downset without repetitions gives the stated bound. The proof only needs closure under resetting entries to zero.

The realization part of the classification uses the two coloring theorems of [width_three.pdf](../pdf/width_three.pdf) and the ordered-template construction. These have written proofs. The Lean scripts verify the necessity and counting steps described above.

## Selection in the diagonal construction

[DiagonalTables.lean](DiagonalTables.lean) contains `ds.diagonal_tables` for the [shorter proof](../pdf/compression_by_diagonals.pdf). The explicit hypothesis `two_palettes W K` is the diagonal coloring lemma for the mark set W and the small color set K. The proof of this hypothesis is on pages 3 and 4 of the draft. The site graph can be any finite digraph with no loops or opposite arcs.

For every finite larger palette P, Lean constructs finite configurations and public symbols. Each site coloring can see the entire indexed arrays of marks at all predecessor sites, in addition to the current public query symbol. There is a single configuration making every site coloring constant over query marks with the predecessor arrays fixed. For independent configurations the same symbols give the decoder functional tables for every ordered site pair and every self-map f of W. For a subset of tracks choose one representative word in W for each restriction and take f to send a mark to its representative. With S listing those representatives, each valid query survives and any list of distinct feasible visible words has size at most the length of S. This includes repeated tracks and arbitrary visible letters determined by the representative and the position. The independent existence proof of the diagonal coloring, the ordered host and the assembly of the compression scheme are not formalized.

## Uniform covers with no stored records

[FiniteCovers.lean](FiniteCovers.lean) proves `ds.palette_step`, the lower-bound lemma on page 3 of [Uniform list covers](../pdf/finite_covers.pdf). For index sets I, J, K of sizes A, b−2, p it converts the two marginal thresholds p^(p+1) and 2^p·p into 2A+b−2 distinct product labels of a single color. The finite examples and the passage to sequences have written proofs.

## Common binary partitions

[SharedCuts.lean](SharedCuts.lean) proves `ds.shared_cuts`, the mark argument on page 4 of [Positive supports](../pdf/positive_supports.pdf). Each common binary partition must be functional in one direction on each pair of positions. With three or more distinct visible words, one common mark supplies all varying positions and their visible projection is injective.

## Covering by spare factors

[SpareTriangle.lean](SpareTriangle.lean) proves `ds.spare_triangle` from page 4 of [Triangle-free graphs and powers](../pdf/triangle_free.pdf). Freeze the other coordinates. A two-coordinate relation with all individual moves covers three names at every row. At one row the two coordinates each have a sole name and meet the third one together. The theorem forces a triangle in the first copy. The two incidence tables need only the simplicity condition that two different vertices share at most one name.

## Graph dimension of products

[OddChoices.lean](OddChoices.lean) proves `ds.odd_choices` in [Forced deletions in union covers](../pdf/odd_choices.pdf). It gives the dichotomy on two levels of the cube, the certificate with an overlap of size at most two and the obstruction to two common deletions at dimensions a,b on a+b+1 positions. The later results on groups are written proofs.

[TwoDeletions.lean](TwoDeletions.lean) proves `ds.two_deletions` in [How far can one prediction table go?](../pdf/score_limits.pdf). With all sets of size at most two on the first side and one prediction table with cap b on the second, the maximum length is 2b+2. The theorem includes both VC bounds. It uses GraphWalk for the lower bound.

[GraphWalk.lean](GraphWalk.lean) proves the reflecting walk construction. [GraphCut.lean](GraphCut.lean) proves the matching upper bound. The combined theorem `ds.graph_pair` states that the largest binary cube generated by unions of two set systems of VC dimensions at most one and b has 2b+1 positions. The proof of [`graph.classifiers`](audit/GraphTheorem.lean) imports this result and gives the exact equivalence with graph dimension. The star number bounds and intervals with a fixed factor have written proofs in [Graph dimension with one factor fixed](../pdf/graph_pairs.pdf).

## Reproduce the proof

Use Lean 3.51.1 and its bundled leanchecker. The scripts listed here need only the core library. From this directory run

~~~sh
bash check_odd_choices.sh /path/to/lean-3.51.1-linux/bin
bash check_two_deletions.sh /path/to/lean-3.51.1-linux/bin
bash check_graph_pair.sh /path/to/lean-3.51.1-linux/bin
bash check_spare.sh /path/to/lean-3.51.1-linux/bin
bash check_shared_cuts.sh /path/to/lean-3.51.1-linux/bin
bash check_finite_covers.sh /path/to/lean-3.51.1-linux/bin
bash check_diagonals.sh /path/to/lean-3.51.1-linux/bin
bash check_profile.sh /path/to/lean-3.51.1-linux/bin
bash check_hidden.sh /path/to/lean-3.51.1-linux/bin
bash check_rank.sh /path/to/lean-3.51.1-linux/bin
bash check_compression.sh /path/to/lean-3.51.1-linux/bin
bash check_partial_edges.sh /path/to/lean-3.51.1-linux/bin
bash check_all_products.sh /path/to/lean-3.51.1-linux/bin
bash check_many.sh /path/to/lean-3.51.1-linux/bin
bash check.sh /path/to/lean-3.51.1-linux/bin
~~~

The scripts verify `ds.partial_family.edges` (652 declarations), `ds.odd_choices` (510 declarations), `ds.two_deletions` (476 declarations), `ds.graph_pair` (536 declarations), `ds.spare_triangle` (37 declarations), `ds.shared_cuts` (138 declarations), `ds.palette_step` (295 declarations), `ds.diagonal_tables` (308 declarations), `ds.compression_profile` (555 declarations), `ds.hidden_count` (454), `ds.rank_upper` (487 declarations), `ds.compression_products` (545 declarations), `ds.all_products` (1,475 declarations), `ds.many` (1,234) and `ds.main` (1,113), respectively. The last theorem explicitly includes the eight-input example. Omit the directory argument if both binaries are on PATH. Each script starts from source in a fresh temporary directory, uses one thread, typechecks imported declarations at trust level zero, exports the indicated theorem and its dependencies, and replays the export with the separate checker. The `ds.spare_triangle` export uses no axioms. The other scripts require exactly propext, quot.sound and classical.choice in their exports. The tested Linux archive from the [Lean community release](https://github.com/leanprover-community/lean/releases/tag/v3.51.1) has SHA-256 `34c6e65d90f6b9161b2b5acdfb24baf8f3d59ec20d5090ba9688bf8a9b0765aa`.

## Proof guide

| Source | Content |
| --- | --- |
| Listing, Finite | Finite type operations, cyclic listings and exact cardinality |
| Graphs, Layers, Paths | Stability, the three layers, simple paths and their deletion |
| Pairs | The two-coordinate and edge–color tests after routing |
| Systems, Lift | The three invariants and the step from r to r+1 |
| Twins, AddGraph, Existence | Turning the color into a graph, then induction on width |
| Dimension, Slots | The DS definitions, inputs and labels of the class |
| Marginal, Moves, Square | Upper bound on one factor, explicit moves and product witnesses |
| BinarySpan, Count, Cylinders, Lines | Binary linear algebra, double counting and a low-degree row |
| Upper, SharpSquare | Product upper bound, sharp squares and the case (3,3) |
| Adjoin, Maximum | Independent binary inputs, products from the sum through the maximum |
| Anchors, SmallProducts, Spectrum | General lower bound, binary examples and the entire interval |
| Tensor | Finite dependent product and the general upper bound |
| Cards, Boards, Survey, BoardBound | Tags, slots and the dimensions of the marginal classes |
| Allocation, CardMoves, HandMoves, Responses | Vacancies, endpoint changes and tag transfers |
| Positions, Joint, Top | All product moves, position count and sharp powers |
| Dependent, Bottom | Regrouping witnesses and the general lower bound |
| CountsMany, SplitTotal | Binary examples below the sum |
| Separate, AddMany, Many | Adjoining free bits and the full interval |
| Enumeration, Imitates, Unions | Countability, finite equality patterns, combining classes |
| Matrices, Universal | One class per dimension and all mixed maxima |
| PowerPrefix | Extremality at every smaller power |
| Partial, AllProducts, PartialEdges | Partial domains, the combined statement and the boundary cases |
| Maximal, Cofinal | A maximality principle and selection over arbitrary finite restrictions |
| Rank, ThinBlocks, RankUpper | List DS dimension, restrictions on disjoint groups and the product bound |
| RecordLists, Receivers | Width on a grid, indexing records and compactness of decoders |
| Transfer, ComposeLists | A fixed probe sample and composition using actual paired records |
| ListProducts, Compression | Product laws for B and β with arbitrary alphabets |
| Cuts, FiberCodes | Dichotomy for pairs of marks, injection by smallest separating fibers |
| SmallCodes, MarkCells, HiddenCount | Three- and four-word codes, group capacities and the projected bound |
| ListFilters, WordBounds | Combining projection schemes, common words on finite alphabets |
| Subtasks, Shifts, CompressionProfile | Padding omitted positions, monotonicity and downset witnesses |
| PublicSymbols, SitePair, AllSites | Combining palettes, one ordered pair and simultaneous finite selection |
| OddChoices | Local overlap rules and an obstruction to multiple one-bit repairs |
| TwoDeletions | Exact cube length for two deletions and one prediction table |
| GraphWalk, GraphCut | Union-shattered positions at VC budgets 1 and b |
| SpareTriangle | The triangle forced by three moves of private spares |
| SharedCuts | Equality of varying marks under all common binary cuts |
| FiniteCovers | Packing column profiles, selecting two columns and recovering all additional labels |
| ListRelations, DiagonalTables | Functional determination, survival and the visible list bound |

The proof of [the many-factor result](../pdf/many_ds_products.pdf) allows each factor to ignore a subset of a common system of width K. A blank block retains a hidden edge incident with the root. This restriction still permits every needed move. Every participant has access to a tag and slot named for each factor. The joint witness in a block uses only the participants' tag names and omits the largest factor's slot. The proof checks a transfer as an actual two-factor update of one joint label.

The construction follows [the research draft](../pdf/sharp_ds_products.pdf) with two harmless variations. It stores a separate coordinate for the layer, shifted on every arc, so a sum over coordinates is unnecessary. When doubling the uncolored relation it shares the vertices of the two copies and keeps their edges distinct. At a fixed edge the copy is determined, which suffices for the stability tests. All graphs in a system use common ambient types for labels and vertices, permitting unused names.

The upper bound follows [Wang's preprint](https://github.com/Lixiaoyiao/learning-theory-lean/blob/main/papers/01_direct_sums_learning_theory.pdf), Theorem 6.2 and Appendix D. The formal proof works over the field of two elements. It recovers indicators of individual rows by considering a smallest projection with a missing indicator. A generating list of at most N elements, including the constant one, suffices on N distinct rows. For each coordinate the generators depending on it must account for all rows except one per line. This supplies the strict average bound on the number of moves. The file [Upper.lean](Upper.lean) explicitly removes duplicate traces before applying this result.

The checker establishes the formal statement with these definitions. It does not evaluate the separate concrete search data or establish any claim of priority.

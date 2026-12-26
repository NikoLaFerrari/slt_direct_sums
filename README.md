# Direct sums in learning theory

Start with the [research overview](pdf/direct_sums.pdf). It gives the main results, proof ideas, examples, limits, and open directions. The [collected edition](pdf/direct_sums_collected.pdf) includes the same overview and the supporting papers. Its catalogue and outline link to the papers, with a return link at the lower left of each appended page.

Both editions use [one master LaTeX source](tex/direct_sums.tex). The individual papers keep their own LaTeX sources and local page numbering. The [earlier notebook](pdf/ds_product_witnesses.pdf) and [search index](laptop_search.md) document earlier stages, including questions subsequently answered.

[Browse all papers by topic](pdf/README.md) · [PDFs](pdf/) · [LaTeX sources](tex/) · [Original COLT questions](pdf/colt2024.pdf)

## Reading paths

- [Projections and unequal graph dimensions](pdf/graph_projections.pdf) gives a new upper bound for Question 6. As a/b tends to zero, the coefficient on √(ab log(b/a)) in the upper bound for M(a,b) − 2b falls from 2 to √2. The same bound holds for any fixed positive covered fraction. There are also restrictions on how many disjoint blocks one first family can serve. The [finite checks](search/graph_projections.py) include overlapping projection sets.

- [Why randomized summaries can still cost too much](pdf/posterior_limit.pdf) rules out using posterior sampling to prove the proposed two-sample coverage rate for all input laws, even allowing arbitrary randomization in the summary. On a 900-task example the unrestricted coupling beats the proposed bound. The [checks](search/posterior_limit.py) only need rational bounds on single columns and powers.

- [Posterior couplings in the coverage problem](pdf/coverage_messages.pdf) gives the best possible cost at any fixed deterministic summary of two rows in the two-example problem of Question 3. Every such summary fails to achieve the conjectured bound on one three-task law. A separate example survives combining many copies in one summary. The [exact checks](search/coverage_messages.py) cover the finite tables and the signs of the perturbations. The unrestricted rate is open.

- [Forced deletions in union covers](pdf/odd_choices.pdf) proves that a one-deletion cover on 2d+1 positions at VC budget d must sometimes force a unique deletion. This rules out coordinating three such blocks with a VC-two family that takes at most one position per block. The [Lean proof](lean/OddChoices.lean) covers the underlying choice theorem, the short certificate and the two-family obstruction. The extension to arbitrary VC-one first families for d ≤ 5 is a written proof.

- [How far can one prediction table go?](pdf/score_limits.pdf) proves the exact length 2b+2 for two deletions with a single prediction table and a uniform bound for each fixed deletion budget. See the [Lean proof](lean/TwoDeletions.lean) and [finite checks](search/score_limits.py). The unrestricted excess in Question 6 remains open.

- [Periodic scores in graph products](pdf/graph_periodic.pdf) extends the square-root gain in Question 6 to a/√b tending to infinity when a/b tends to zero. A common walk constraint reduces the dimension of the union. The [finite checks](search/graph_periodic.py) include the score comparison, uniform permutations and small unions.

- [Graph dimension via two cost tables](pdf/graph_grid.pdf) gives a variational formula for the asymptotic region in Question 6. A grid and two six-position rules improve the lower bound on the equal-dimension ratio to 6.2514629. The [checker](search/graph_grid.py) verifies the printed tables, all restrictions and the density calculation.

- [Two-coordinate blocks and the coverage exponent](pdf/coverage_blocks.pdf) solves the length-two optimization in the Question 3 rate problem, proves a restriction on full-support optimizers in every length and gives a certified three-task example where one coupling strategy loses too much. The [checks](search/coverage_blocks.py) use exact fractions.
- [Dependence across groups of tasks](pdf/coverage_groups.pdf) explains how the finite optimization controls many groups. Dependence inside pairs gives no improvement to the worst exponential rate when dependence across pairs is sublinear. The unrestricted rate is still open.

- [Fixed samples and symmetric inputs](pdf/symmetric_assignment.pdf) gives the finite size reduction and an asymptotic formula for the harder product in Question 3. It includes the leading constant and an oscillating correction. Input sets have permutation symmetry. Conditional label laws are arbitrary.
- [An entropy bound for the coverage exponent](pdf/coverage_entropy.pdf) gives a bound for unrestricted input laws and a sharp rate under a sublinear dependence condition. It covers unequal task weights and prefix selection by independent priorities. The single-coordinate solution is strictly locally optimal in every fixed block. Global optimality is open.

- [Leading constants for uniform convergence of powers](pdf/gaussian_powers.pdf) gives the limit for Question 2 when the number of tasks grows more slowly than the number of examples. Two four-predictor classes on three inputs have equal deviations at every law and sample, yet their constants differ by √2. The paper also gives the minimum of all four positive-ratio limits at fixed Natarajan dimension.
- [Why testing pairs is optimal under permutation symmetry](pdf/pair_tests.pdf) proves the optimal law for the one-free-bit product in that regime under task symmetry. The leading constant is between 0.42178 and 0.42194. The [interval proof](search/pair_tests.py) uses integers. The unrestricted constant remains open.

- [Identical binary curves and the largest ambiguity under powers](pdf/binary_separation.pdf) gives the sharp dependence in Question 2 on dimension, power and sample size. At graph dimension D ≥ 2 the gap can reach order √D. One pair of finite classes per dimension works at all powers and sample sizes. The parameter thresholds are existential. The [checks](search/binary_separation.py) cover finite ingredients of this proof.

- [Learning curves when tasks and sample size grow together](pdf/proportional_growth.pdf) proves convergence at every positive limiting ratio of tasks to examples. It gives one formula for realizable and agnostic risks and both directions of uniform deviation. The four limits are concave. The proof also gives an exponential bound on the cost of determinism.
- [The realizable transition for a product of partial assignments](pdf/assignment_transition.pdf) evaluates the limiting coverage curve, the smallest nonzero limiting realizable risk, and the frequencies required of nearly worst laws. Page 20 illustrates why two groups of tasks can be needed.
- [Conflicting assignments in agnostic direct sums](pdf/conflict_matching.pdf) addresses Question 3. In the partial-assignment product, randomized agnostic excess equals randomized realizable risk for every n with r ≥ 20n, and for all sufficiently large n with r ≥ 8.1n. These are sufficient conditions. The paper also distinguishes the deterministic case and proves strict separation at small ratios.

- [Leading constants for realizable PAC direct sums](pdf/pac_constants.pdf) addresses the unnumbered distribution-free question on page 2 of the COLT paper on countable spaces. With deterministic learners and finite positive leading constant, the best possible limiting ratio to the union bound is 0.53227128… for two tasks and 1/2 for each fixed power of at least three. The proofs use [interval arithmetic](search/pac_two.py) and [polynomial certificates](search/pac_blocks.py).

- [Fixed-marginal learning](pdf/fixed_marginal.pdf) addresses COLT Question 1 in the jointly Borel model, including the finite-alphabet classification and equal-curve examples.
- [Three candidates after one example](pdf/three_candidates.pdf) classifies every limiting interval in Question 1 with three candidates. The achievable upper endpoint jumps just above 4/7. The spread is strictly below 9/5 in general and at most 3/2 for an asymptotically geometric deterministic one-task curve. Both thresholds are sharp, with a diagram on page 36.
- [Limit sets at a fixed input law](pdf/fixed_limit_sets.pdf) removes the bounded-candidate hypothesis for purely atomic input laws in Question 1. A mixed law yields any compact set of limiting ratios strictly above 3/4. The example on pp. 16–17 gives nested classes with identical deterministic one-task curves and limit sets {4/5} and {4/5, 1}.
- [Oscillation at a fixed input law](pdf/fixed_oscillation.pdf) extends Question 1 to countably many labels. A finite class and a countable class have the same deterministic curve. For the larger class the ratio to the union bound can have any prescribed closed interval of limits strictly above one half. Page 18 plots an example.
- [The largest ambiguity in uniform convergence under powers](pdf/uniform_ambiguity.pdf) gives the sharp order of the largest product rate ratio for a common marginal curve in Question 2. It also gives a test for agreement and an optimal estimate based on the curve.
- [Three labels suffice](pdf/ternary_separation.pdf) sharpens the Question 2 separation to the smallest alphabet for a fixed pair. It also gives exact equal-curve examples on finite domains up to any prescribed power range. Both parameter thresholds in this draft are existential.
- [Identical uniform convergence curves and different product rates](pdf/uniform_counterexample.pdf) answers the curve-only version of COLT Question 2 negatively with four labels. The equalities are simultaneous over all sample sizes for all sufficiently large dimensions. The proof gives no explicit dimension threshold.
- [Uniform convergence of powers](pdf/uniform_powers.pdf) gives a rate for binary classes in terms of two values of the original curve. [Exact uniform-convergence thresholds](pdf/uniform_saturation.pdf) determines when the rate equals one in every power. Both address Question 2. Page 3 of [Graph dimension of powers](pdf/graph_powers.pdf) contains the corrected limit proof.
- [Agnostic learning curves under powers](pdf/agnostic_powers.pdf) gives the two rates in Question 3 and classifies the exact equal-curve ambiguity for countable spaces with deterministic learners. [Agnostic risk with one or two examples](pdf/agnostic_boundary.pdf) proves the small-sample classification it uses.
- [How many complete words are needed after one observation?](pdf/completion_words.pdf) determines the exponential number of full assignments needed to supply the answers of a successful deterministic learner in Question 3. It gives the sharper normal transition for randomized learners and a private entropy law. A proper learner needs linear entropy for full relative success. A learner answering different tests separately needs at most log₂ r + O(log log r) fair bits. See the [checks](search/completion_words.py).
- [Exact attainment after one observation](pdf/exact_completion.pdf) gives the least support and entropy of an optimal proper learner for sufficiently many tasks. For arbitrary prediction functions it determines the least uniform seed size at large even and many odd task counts. Bounded fair bits cannot suffice for exact success when m has an odd prime factor. See the [checks](search/exact_completion.py).

- [One complete word and slowly growing families of words](pdf/small_word_counts.pdf) proves the sharp order √r (2−1/m)^(−r) for success with a deterministic proper hypothesis after one observation. For binary labels the exponential base rises from 2/3 with one word to 4/5 with any diverging subexponential family. The [checks](search/small_word_counts.py) use the standard library.
- [One sample in the partial-assignment product](pdf/one_sample_layers.pdf) gives the exact worst input laws with private randomness and one realizable sample, the leading factor for many tasks, and a strict deterministic loss for every finite number of names m ≥ 2 and every positive power. Pages 23–30 handle 7 and 15 tasks with two names using signed pairings and integer Gram matrices. The [checks](search/one_sample_layers.py) verify the pairing counts, component arithmetic and small quadratic forms.
- [Agnostic excess risk near one](pdf/agnostic_saturation.pdf) evaluates the harder product in Question 3 more precisely. It proves an equivalent in terms of coverage for all sample sizes of at least two as the task-to-sample ratio grows. The explicit leading term has a stated range. The fixed-sample optimization over block lengths is open beyond one example.
- [Graph dimension with unequal factors](pdf/graph_unequal.pdf) gives a square-root lower bound for the excess above twice the larger dimension under a joint growth condition. The proof uses a comparison of deletion scores with paths through independent fair bits.
- [Graph dimension of products](pdf/graph_constants.pdf) gives the upper bound of 8.383 and the earlier one-sided lower bound of 5.6 at equal dimensions. At dimension two the maximum lies between eight and eleven. The [finite checks](search/graph_constants.py) use exact arithmetic.
- [Graph products with a fixed factor](pdf/graph_pairs.pdf) addresses Question 6. The maximum at dimensions 1 and b is 2b+1. The proof includes a [Lean verification](lean/GraphCut.lean) of the finite set system identity.
- [Ordinary DS dimension of finite products](pdf/many_ds_products.pdf) gives the full interval. The [eight-input example](pdf/explicit_eight.pdf) has independent finite checks.
- [Powers of a fixed class](pdf/ds_powers.pdf) and [edge coverings by spare factors](pdf/spare_colors.pdf) develop the fixed-class problem. [Triangle-free graphs and powers](pdf/triangle_free.pdf) completes the dimension-two spectra through power 17 and gives covering bounds in terms of girth.
- [Graph dimension](pdf/graph_powers.pdf) includes the application to periodic boxes and cubes. [Different list ranks](pdf/cross_rank_ds.pdf) concerns higher-rank DS dimension.
- [Compression by diagonals](pdf/compression_by_diagonals.pdf) gives the general profile theorem. [Finite alphabets](pdf/finite_label_compression.pdf) and [rectangular decoders](pdf/rectangular_compression.pdf) impose further restrictions.
- [Uniform list covers](pdf/finite_covers.pdf) gives exact minimum powers and simultaneous pair widths when a stage index is public and the decoder has no sample records.
- [Positive supports](pdf/positive_supports.pdf) gives sharp maxima with prescribed pair widths, the largest profiles after independent erasure, and a fourth-power spectrum with a gap at 43.
- [Lean verification](lean/README.md) lists the precise statements checked by the kernel. Written proofs and tests have separate scopes.

## Updating the editions

Edit [the master source](tex/direct_sums.tex). Add new findings to their topical sections, revise open questions and the dated log, and check the proof status. Use one `\record{stem}{Title}{Description}` line for each included paper with its source at `tex/stem.tex` and its compiled paper at `pdf/stem.pdf`.

Run this command from the project root to rebuild both editions and the [paper index](pdf/README.md) offline.

```sh
python3 build_direct_sums.py
```

The [builder](build_direct_sums.py) uses the Python standard library, pdfLaTeX with the fonts and packages named at the top of the source, and qpdf supporting JSON v2. It builds in a temporary directory, validates the pages, internal destinations and bookmarks, then publishes under the existing names. A standalone overview also compiles directly with pdfLaTeX. Recompile a changed companion paper before building the collection. The [source guide](tex/README.md) shows how to keep build products separate.

## Files and reproducibility

The main project is the live copy. Programs are in [search](search/) and [lean](lean/). Historical working files, saved references, verification logs and the offline replay are under [research](research/README.md). The paper that posed the problems is [Hanneke, Moran and Waknine, COLT 2024](https://proceedings.mlr.press/v247/hanneke24c.html). The source guide in the overview distinguishes that paper, Wang's preprint, and the work in this directory.

### Restoring the proof archives

The papers, master source, Lean proofs, search programs, verification logs and [pause notes](RESUME.md) are in Git. The [December 23 replay](research/slt-result-20261223-1148-CET/README.md) includes its own offline toolchain. The workbench in Git contains historical source and notes. Repeated checkpoints, build caches and intermediate solver files stay on the original machine.

The ten compressed SAT proof archives are [private release assets](https://github.com/NikoLaFerrari/slt_direct_sums/releases/tag/proofs-2026-12-26). Only the checks that replay these proofs need the download. From the repository root, with the GitHub CLI signed in, run

```sh
gh release download proofs-2026-12-26 --repo NikoLaFerrari/slt_direct_sums --pattern '*.tar.xz' --dir search --skip-existing
sha256sum --check search/proof-archives.sha256
```

The [search index](laptop_search.md) describes the individual checks and their dependencies.

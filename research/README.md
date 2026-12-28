# Research archive

The [main project](../README.md) contains the live reports and working source. This directory holds the proof audit, verification logs and the offline replay. The [paper index](../pdf/README.md) links to the live documents.

## Offline checks

Run `python3 -B research/slt-replay-1148.py` from the repository root. Add `--full` for all eight original Lean checks and the additional Python tests on x86-64 Linux. The [manifest](replay.sha256) retains the original hashes for the 112 shared Lean and search files, the compiler archive and the two reference papers. The replay now reads those files directly from [lean](../lean/), [search](../search/) and [pdf](../pdf/).

[Six-paper audit](headline-audit.md) gives individual verdicts and proof dependencies. The [short guide](../pdf/headline_audit.pdf), [Lean transcript](headline-lean.log), [arithmetic checks](headline-audit-tests.log) and [replay instructions](../lean/audit/README.md) accompany it.

[Ordinary DS and compression](#ordinary-ds-and-compression) · [Graph dimension](#graph-dimension) · [Fixed marginals and realizable PAC](#fixed-marginals-and-realizable-pac) · [Uniform convergence](#uniform-convergence) · [Agnostic risk and coverage](#agnostic-risk-and-coverage) · [Growing numbers of tasks](#growing-numbers-of-tasks)

## Ordinary DS and compression

- [24 December replay](run24-proof.log) records the checks. The [eight-input run](eight24.log) used both Python and the exhaustive marginal check in C++. The [spare-color tests](fan-tests.log) cover the newer 14th- and 17th-power examples.
- [Palette proof replay](finite-covers-lean.log) and [finite cover tests](finite-covers-tests.log) check the lower-bound step and small instances from [Uniform list covers](../pdf/finite_covers.pdf).
- [Common binary cuts](shared-cuts-lean.log) and [positive support tests](positive-supports-tests.log) record the new Lean replay and the finite checks for [Positive supports](../pdf/positive_supports.pdf).
- [Triangle lemma replay](spare-triangle-lean.log) and [graph and power checks](triangle-tests.log) support [Triangle-free graphs and powers](../pdf/triangle_free.pdf). The [rank search](rank-pilot.log) records the deletion sequences of five selected tables. [The replay script](../search/rank_pilot.py) includes their full adjacency data.

## Graph dimension

- [Question 6 proof replay](graph-pair-proof.log) and [finite checks](graph-pairs-tests.log) support [Graph dimension with one factor fixed](../pdf/graph_pairs.pdf).
- [Graph product checks](graph-constants-tests.log) verify the two binary families at eight positions, the trace and entropy bounds and the short cost tables for [Graph dimension of products](../pdf/graph_constants.pdf).
- [Grid certificate](graph-grid-tests.log) compares the four graph cost tables with the printed lists and checks all restrictions, unions, polynomial comparisons and small repair examples in [Graph dimension via two cost tables](../pdf/graph_grid.pdf).
- [Unequal dimension tests](graph-unequal-tests.log) check forcing patterns, deletion recursions, monotone paths and boundary laws for [Graph dimension with unequal factors](../pdf/graph_unequal.pdf).
- [Periodic score checks](graph-periodic-tests.log) verify deletion recursions, fixed-weight sampling, walk corrections and small unions in [Periodic scores in graph products](../pdf/graph_periodic.pdf).
- [Graph projection checks](graph-projections-tests.log) verify the finite comparisons, the local counting step with overlapping sets and the fixed-set inequalities in [Projections and unequal graph dimensions](../pdf/graph_projections.pdf).
- [Lean replay](two-deletions-lean.log) and [finite tests](score-limits-tests.log) cover the two-deletion theorem and examples in [How far can one prediction table go?](../pdf/score_limits.pdf).
- [Lean replay](odd-choices-lean.log) and [finite checks](odd-choices-tests.log) for [Forced deletions in union covers](../pdf/odd_choices.pdf).

## Fixed marginals and realizable PAC

- [Question 1 checks](fixed-marginal-tests.log) support [Fixed-marginal learning](../pdf/fixed_marginal.pdf).
- [Three-candidate checks](three-candidates-tests.log) cover earlier triple demands, capacity reductions, path and branch assignments, residual transfers, density extrema, exact local risks and interval arithmetic in [Three candidates after one example](../pdf/three_candidates.pdf).
- [Fixed-marginal oscillation checks](fixed-oscillation-tests.log) cover the edge assignments and every finite-component risk in the selected small instances of [Oscillation at a fixed input law](../pdf/fixed_oscillation.pdf).
- [Fixed-marginal limit sets](fixed-limit-sets-tests.log) record the finite atomic, vector and transition checks for [Limit sets for direct sums at a fixed input law](../pdf/fixed_limit_sets.pdf).
- [Two-task interval proof](pac-two-proof.log) and [polynomial certificates](pac-blocks-tests.log) verify the analytic reductions in [Leading constants for realizable PAC direct sums](../pdf/pac_constants.pdf) for two through five tasks. The general Poisson limit and additivity arguments are written proofs.

## Uniform convergence

- [Question 2 threshold checks](uniform-saturation-tests.log) and [star number and rate checks](uniform-powers-tests.log) support the two uniform convergence papers in the live project.
- [Question 2 separation checks](uniform-counterexample-tests.log) cover the derivative identity, the signs, the small-sample benchmark and finite instances of the graph arguments.
- [Binary separation tests](binary-separation-tests.log) check table entries, replacements, all 65,536 error patterns on a product list, derivatives and covariance identities in [Identical binary curves](../pdf/binary_separation.pdf).
- [Ternary separation checks](ternary-separation-tests.log) verify finite instances and local identities for the three-label proof, including both conditional splits used to control the sign difference.
- [Uniform convergence ratio checks](uniform-ambiguity-tests.log) certify the finite simplex bounds and Gaussian inequalities for the [sharp comparison in Question 2](../pdf/uniform_ambiguity.pdf).
- [Gaussian experiment checks](gaussian-powers-tests.log) cover parity, labels and covariances in [Leading constants](../pdf/gaussian_powers.pdf). The [pair bounds](pair-tests.log) certify the numerical margins in [Why testing pairs is optimal under permutation symmetry](../pdf/pair_tests.pdf).

## Agnostic risk and coverage

- [Question 3 checks](agnostic-powers-tests.log) verify the rational mode tables, small-game identities, and examples for the two agnostic papers.
- [Agnostic saturation checks](agnostic-saturation-tests.log) verify small coverage calculations, the block conditioning bound and the selection rule in [Agnostic excess risk near one](../pdf/agnostic_saturation.pdf).
- [One-sample coverage tests](one-sample-layers-tests.log) verify exact rational instances of the intersection matrices, scalar bounds, direct sums, binary divisibility, deterministic row estimates, signed matchings, component sizes and Schur complements in [One sample in the partial-assignment product](../pdf/one_sample_layers.pdf).
- [Word count checks](completion-words-tests.log) verify size probabilities, nested conditional means and clipping estimates for [How many complete words are needed after one observation?](../pdf/completion_words.pdf), with separate numerical evaluations of the limiting ratio.
- [Exact attainment checks](exact-completion-tests.log) verify denominators, central distributions, ratios of level means and the numerical cutoffs in [Exact attainment after one observation](../pdf/exact_completion.pdf).
- [Small word counts](small-word-counts-tests.log) check all priority orderings on a binary three-cube, level counts, chains, graph bounds and unique supersets for [One complete word and slowly growing families of words](../pdf/small_word_counts.pdf).
- [Symmetric-input tests](symmetric-assignment-tests.log) cover row sizes and the change of law in [Fixed samples and symmetric inputs](../pdf/symmetric_assignment.pdf). [Entropy tests](coverage-entropy-tests.log) check posterior couplings, weighted sampling and the curvature calculation in [An entropy bound for the coverage exponent](../pdf/coverage_entropy.pdf).
- [Block and coupling tests](coverage-blocks-tests.log) verify the probability tables, the three retention intervals and finite inequalities in [Two-coordinate blocks and the coverage exponent](../pdf/coverage_blocks.pdf).
- [Posterior checks](coverage-messages-tests.log) cover all tables in the three-task example and the sign calculation in [Posterior couplings in the coverage problem](../pdf/coverage_messages.pdf).
- [Randomized posterior checks](posterior-limit-tests.log) enclose the one-column statistics and verify the estimates across 900 tasks in [Why randomized summaries can still cost too much](../pdf/posterior_limit.pdf).

## Growing numbers of tasks

- [Block comparisons](proportional-growth-tests.log) check finite Bayes values, signed scores, translations and rounding in [Learning curves when tasks and sample size grow together](../pdf/proportional_growth.pdf).
- [Numerical evaluation of the limiting curve](assignment-limit-evals.log) illustrates the contact calculation for [The realizable transition](../pdf/assignment_transition.pdf). The [coverage checks](assignment-checks.log) use exact rational arithmetic for the finite probability identities and pivotal counts.
- [Conflict matching tests](conflict-matching-tests.log) check greedy insertion and deletion, conditional sampling and the numerical inequalities in [Conflicting assignments in agnostic direct sums](../pdf/conflict_matching.pdf).

## Earlier snapshots

The [December release tag](https://github.com/NikoLaFerrari/slt_direct_sums/tree/proofs-2026-12-26/research) preserves the old workbench, split LaTeX drafts, search intermediates and the original 23 December snapshot. The [research notes](../RESUME.md) retain the two unverified graph arguments. For the superseded 24 December review, see the [original source](https://github.com/NikoLaFerrari/slt_direct_sums/blob/proofs-2026-12-26/opencode_review.tex) and the [correction](headline-audit.md#2-fixed-marginal-learning).

To reproduce the archived snapshot exactly, run the following in a clone with the tag available. It extracts the snapshot to a separate directory and verifies its original manifest.

```sh
snapshot=research/slt-result-20261223-1148-CET
dest=$(mktemp -d)
git archive proofs-2026-12-26 "$snapshot" | tar -x -C "$dest"
python3 -B research/slt-replay-1148.py --directory "$dest/$snapshot"
```

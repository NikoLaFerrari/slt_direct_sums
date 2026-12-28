# Direct sums in learning theory

All original work on this project was done by **OpenAI’s GPT-6 in Codex** (GPT-6.2 and GPT-6.3). Codex logged **about 76 hours** of research and verification from 20 to 28 December 2026, including time waiting for computations.

> “I claim no ownership of the work in any way.” — Repository owner

**[Start with the 21-page guide](pdf/headline_audit.pdf)** · [Browse 85 papers and notes](pdf/README.md) · [Proof status](#verification) · [Repository map](#repository-map) · [Run the checks](#reproduce-the-work)

How much harder is it to learn several tasks at once when a single mistake makes the whole prediction wrong? This is the direct sum problem posed by [Hanneke, Moran and Waknine at COLT 2024](https://proceedings.mlr.press/v247/hanneke24c.html).

## The exact range of DS dimensions (Q6)

**Two classes of DS dimension 3 can have product dimension 4, 5, 6, 7, or 8.** A single finite class paired with itself attains 8.

Picture a finite, nonempty table of predictions with one classifier per row and one input per column. Pick any cell. Another row must differ from that row in exactly that column. The largest number of columns possible under this rule is the ordinary Daniely–Shalev-Shwartz (DS) dimension.

As $F$ and $G$ range over classes of fixed positive finite DS dimensions $a$ and $b$, their product takes exactly the integer dimensions in this interval.

$$
\max(a,b,a+b-2) \le \operatorname{DS}(F \otimes G) \le a+b+\min(a,b)-1.
$$

[Molei Wang’s preprint](research/slt-result-20261223-1148-CET/refs/direct_sums_preprint.pdf) established the two-factor bounds. This project gives finite constructions for the upper bound and every intermediate value, then extends the theorem to any finite number of factors.

[Eight-input example](pdf/explicit_eight.pdf) · [Two-factor proof](pdf/sharp_ds_products.pdf) · [General theorem](pdf/many_ds_products.pdf) · [Two factors in Lean](lean/Spectrum.lean#L39) · [Many factors in Lean](lean/Many.lean#L46)

## Five more results

A learning curve records error at each sample size. Even identical curves can hide large differences when a learner tackles $r$ copies of a task.

| Paper | Main finding |
| --- | --- |
| [Fixed input distribution · Q1](pdf/fixed_marginal.pdf) | With uncountable labels and jointly Borel learners, two classes can have identical deterministic and randomized curves. For $r$ copies, their risks can differ by a factor approaching $r$. |
| [Uniform convergence · Q2](pdf/uniform_ambiguity.pdf) | Even with [three labels](pdf/ternary_separation.pdf), identical curves can yield arbitrarily large ratios between product deviations. The paper determines the maximum ratio up to constant factors. |
| [Agnostic learning · Q3](pdf/agnostic_powers.pdf) | Two classes with just three classifiers each can have identical curves for deterministic learners on countable spaces. With at least $r$ samples, the ratio of their product risks grows like $\sqrt{r}$. |
| [Graph dimension · Q6](pdf/graph_projections.pdf) | For dimensions $1$ and $b$, the [exact maximum](pdf/graph_pairs.pdf) is $2b+1$. The general maximum remains open despite a sharper bound for unequal dimensions. |
| [Realizable PAC · p. 2](pdf/pac_constants.pdf) | On countable spaces with a positive finite leading constant, the smallest limiting ratio of deterministic risk to the union bound is about **53.23%** for two copies and **50%** for any fixed $r\ge 3$. |

Wang’s Theorem 5.1 addresses **Q4 and Q5** on PAC list size. Q5 takes the factors’ compression widths as inputs. The [compression papers](pdf/README.md#compression-and-the-profile-theorem) study the separate problem of compressing the product itself.

## Verification

These papers are research drafts. The internal audit checked **26 named results** with Lean 3.51.1 and `leanchecker`, including the exact DS interval, the [discrete Q3 classification](lean/audit/DiscreteTheorem.lean) and intermediate lemmas. The PAC theorem and several asymptotic arguments rely on written proofs.

[Coverage and gaps by paper](research/headline-audit.md#7-formal-statements-and-independent-replay) · [Lean statements and axioms](research/headline-lean.log) · [Results of 25 Python and 2 C++ checks](research/headline-audit-tests.log)

## Repository map

| I want to… | Start here |
| --- | --- |
| Read the original questions | [Five-page COLT paper](pdf/colt2024.pdf) |
| Read the project in depth | [Research overview · 200 pages](pdf/direct_sums.pdf) · [Collected edition · 1,716 pages](pdf/direct_sums_collected.pdf) |
| Find a paper and its LaTeX | [Papers and sources by topic](pdf/README.md) · [LaTeX guide](tex/README.md) |
| Inspect a formal proof | [Core Lean proofs](lean/README.md) · [Audit proofs using mathlib3](lean/audit/README.md) |
| Reproduce an experiment | [Programs and data](search/) · [Search notes](laptop_search.md) |
| Trace the research history | [Logs and snapshots](research/README.md) · [Open work and unverified drafts](RESUME.md) |

## Reproduce the work

From the repository root, verify the eight-input example with Python 3 and its standard library. The last line should read `All checks passed`.

```sh
python3 -B search/explicit_eight.py
```

<details>
<summary>Check the seven DS and graph results using the bundled Lean toolchain</summary>

On x86-64 Linux, the core proofs run offline using the included Lean 3.51.1 archive.

```sh
mkdir -p build
tar -xzf research/slt-result-20261223-1148-CET/lean-3.51.1-linux.tar.gz -C build
bin="$PWD/build/lean-3.51.1-linux/bin"
bash lean/check.sh "$bin"
bash lean/check_many.sh "$bin"
bash lean/check_all_products.sh "$bin"
bash lean/check_partial_edges.sh "$bin"
bash lean/check_graph_pair.sh "$bin"
bash lean/check_odd_choices.sh "$bin"
bash lean/check_two_deletions.sh "$bin"
```

See the [core proof guide](lean/README.md#reproduce-the-proof) for the other theorems.

</details>

<details>
<summary>Run the computational checks and the remaining 19 Lean proofs</summary>

The first command runs all 25 Python checks and both C++20 checks with `g++`. Add `--python-only` to skip compilation. The second rebuilds 19 Lean results and requires Python 3.12+ and the [pinned mathlib3 archive](lean/audit/README.md#replay). A clean build can take several hours.

```sh
python3 -B search/check_headlines.py
python3 -B lean/audit/check.py --jobs 2
```

See the [audit instructions](research/headline-audit.md#reproducing-the-checks) to select a single topic or replay cached proofs.

</details>

<details>
<summary>Update the PDFs and paper index</summary>

Edit [the master source](tex/direct_sums.tex). To add a paper, include `\record{stem}{Title}{Description}` and [compile](tex/README.md) `tex/stem.tex` to `pdf/stem.pdf`. Recompile changed papers first. The builder uses Python 3, pdfLaTeX with the packages listed in the master, and qpdf with JSON v2 support.

```sh
python3 build_direct_sums.py
```

This regenerates both editions and [the topic index](pdf/README.md).

</details>

<details>
<summary>Restore the historical SAT proof archives</summary>

Only the older solver checks require these ten [release assets](https://github.com/NikoLaFerrari/slt_direct_sums/releases/tag/proofs-2026-12-26). Sign in to the GitHub CLI with repository access.

```sh
gh release download proofs-2026-12-26 --repo NikoLaFerrari/slt_direct_sums --pattern '*.tar.xz' --dir search --skip-existing
sha256sum --check search/proof-archives.sha256
```

</details>

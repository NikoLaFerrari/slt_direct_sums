# The eight-input direct-sum problem

For two classes of ordinary Daniely–Shalev-Shwartz dimension at most three, the extremal product dimension is either seven or eight by Wang's bounds. An eight-input witness using at most four joint labels per input must use four at **at least six inputs**. This rules out the entire four-ternary/four-quaternary and three-ternary/five-quaternary regimes. **3,063** local profiles remain in the smallest open regime, with two ternary and six quaternary joint inputs. The unrestricted seven-versus-eight question remains open. [Original COLT problem, Question 6](https://proceedings.mlr.press/v247/hanneke24c.html) · [Wang preprint, Theorems 6.2 and 7.1](https://github.com/Lixiaoyiao/learning-theory-lean/blob/main/papers/01_direct_sums_learning_theory.pdf)

## What the proof eliminates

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

In the 98-profile batch, each factor sees exactly two pure ternary inputs, two constants and four nonconstant residual inputs. On a residual input, T denotes fiber sizes (1,1,2), B denotes (2,2), and Q denotes an injective projection (1,1,1,1). The six possible shapes were TTTT, TTTB, TTBB, TTTQ, TTBQ and TBBQ. Pages 7–10 prove the exclusion of all three shapes containing Q. Page 8 establishes the full nine-pair support for each remaining marginal. Page 11 excludes TTBB on full nine-edge support by an independently verified SAT proof. Pages 3–4 give the general lower bounds of 1,280 witness rows, or 1,600 if any input takes five joint values. [Research note](ds_product_witnesses.pdf)

Of the historical sixteen, seven used TTTB on both sides, four paired TTTB with TTTT and five used TTTT on both sides. Fixing the binary input of TTTB leaves a cheap three-ternary slice. Among 17,905 supports meeting its activity and boundary restrictions, each forces a product of two cycles in a four-input projection. In TTTT the corresponding four-input support search leaves 19,097 after the containment test. None has enough exceptional lines with three central moves. [Proof, pp. 13–14](ds_product_witnesses.pdf#page=13) · [Exhaustive verifier](search/check_residual_supports.cpp)

In the five-quaternary regime a marginal with two pure ternary inputs always exists. If it also has an injective quaternary input, slices on these three inputs are pseudocubes in a three-by-three-by-four box. Their cycle costs force a small support on the other inputs. A counting proof excludes every case with a nonbinary residual input. A cube orbit enumeration and four checked refutations exclude the all-binary cases. [Proof, pp. 15–16](ds_product_witnesses.pdf#page=15) · [Orbit verifier](search/binary_supports.py)

For marginals with five residual T or B inputs, deleting a projected pair of residual labels and peeling tells us when a whole pure graph must project over that pair. Forced pairs must form a forest. On a single cut at most four contexts can force the same two levels to share a pure cycle. These observations exclude TBBBB, TTTBB, TTBBB and TTTTB. For the final TTTTT case there are six exhaustive formulas. One assumes all private lines have an even certificate. The others fix the largest number of private labels in the context of an exceptional line, from zero to four. [Proof, pp. 17–18](ds_product_witnesses.pdf#page=17) · [Support formula](search/residual_relaxation.py) · [Cut constraints](search/cut_caps.py)

The central counting argument uses the even subspace of each slice. At marginal dimension three, even vectors on three chosen inputs, placed over distinct complementary tuples, must be independent when summed on the chosen inputs. For two chosen inputs, the sum plus the one-coordinate marginal sums must determine all slice vectors. This yields a second upper bound on the same witness. In TBBQ the four binary corners would require at least 16 independent three-input even vectors in a space of dimension 12. The local calculation behind this contradiction also has a short direct exhaustive verifier. [Proof and LaTeX source](ds_product_witnesses.tex) · [Local verifier](search/check_line_prisms.py)

## What the computations establish

- The profile generator reproduced the historical 259 and the intermediate 98 byte for byte. It exhausts the allowed local tables in the stated alphabet range.
- The ternary parity test covers 21,739 pseudocubes. In the 3 by 3 by 4 box the independent layer enumeration finds nine unordered exceptional layer families, one orbit and 216 labeled versions. Each exceptional witness has 24 rows. The reported count and example also appear in the earlier parity work. [Prior enumeration](https://ideosphere.ai/papers/pardim-pseudocube)
- Six seven-edge marginal formulas and four eight-edge formulas have archived DRAT proofs. Each formula is a necessary condition for a witness. CaDiCaL 2.2.1 returned UNSAT, and drat-trim accepted every proof against a freshly regenerated formula. This covers TTTT, TTTB and TTBB at both seven and eight edges. An eleventh proof excludes TTBB even with full nine-edge support. Its unrestricted binary-square cap is nine. The generated formula has 7,878 variables and 32,016 clauses, and its original independent verification took 103.5 seconds. The fourth eight-edge certificate, for TBBQ, is redundant after the counting proof.
- The second proof archive contains fifteen refutations. Four decide binary orbits, nine cover whole marginal shapes or exhaustive cases, and two exclude individual supports that passed the weaker tests. The manifest identifies the generator options, formula sizes, and digests for every proof. [Manifest](search/support_proofs.json) · [Verified proof archive](search/support_proofs.tar.xz)
- On 45 tiny joint instances, the exact encoding agreed with direct enumeration of every nonempty row subset, with 18 satisfiable and 27 unsatisfiable cases. For the 18 positive cases the decoded rows also passed the independent directional-neighbor and dimension checks.
- Exact joint searches on all 98 profiles received 12 solver seconds each and all returned UNKNOWN. Repeating all 30 profiles then left by the quaternary exclusions with the two-input chain filters and a 24-second budget also returned 30 UNKNOWN outcomes. Each formula had 20,736 possible joint rows. The targeted marginal searches on full nine-edge support also tested connected even certificates and slice-dimension bounds in TTTT, TTTB and TTBB for 90 solver seconds each. All three returned UNKNOWN. Several weaker full-support formulas had satisfying assignments whose four-input marginal projections contained pseudocubes. They give no eight-input example.
- The machine used an Intel Core Ultra 7 155H and about 31 GiB of RAM. A solver time limit applies to each instance and excludes generating its CNF. The JSON files preserve the search budgets and outcomes. Only an independently checked witness or a proof is counted as a decision.

## Reproducing the results

Use Python 3.11 or later. The Python enumerations use its standard library. The direct mask enumerations use a C++20 compiler supporting the 128-bit unsigned integer type, such as GCC or Clang. The SAT commands use CaDiCaL and drat-trim. The proof archive contains binary DRAT files, and the manifest records the expected CNF and proof digests. The replay script generates one formula at a time and compares it byte for byte by digest before checking. [CaDiCaL source](https://github.com/arminbiere/cadical/releases/tag/rel-2.2.1) · [drat-trim source](https://github.com/marijnheule/drat-trim)

From the project directory, with a new filename for the export:

```sh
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

## The six-quaternary frontier

The surviving [3,063 profiles](search/profiles3063.json) fall into four groups according to the counts of injective ternary inputs on the two sides. There are 1,880 of type (1,1), 570 of type (1,2), 507 of type (0,2) and 106 of type (2,2). Thus 1,183 admit the two-pure-ternary-input method. On such a side all six residual inputs are nonconstant and of type T or B. The remaining shapes TTBBBB, TTTBBB, TTTTBB, TTTTTB and TTTTTT occur in 207, 297, 330, 270 and 139 profiles, respectively. A profile can have two such marginal types, so these counts overlap.

The first support probes use the projected budgets and cut caps, with an 80-second per-instance solver budget. The TBBBBB and TTBBBB formulas admit supports of 32 and 36 contexts, respectively. Their projected-pair deletions pass an independent implementation. Directly peeling their four-input residual projections exhibits a 16-row pseudocube in each case. Each support therefore already violates the marginal rank bound before assigning the pure labels. Both exact filling refutations also verify. [Probe ledger](search/six_probes.json) · [32-context support](search/six_TBBBBB_support.json) · [36-context support](search/six_TTBBBB_support.json)

Adding the exact residual rank test to the support model excludes **all TBBBBB supports**, removing 108 six-quaternary profiles. The other four mixed T/B shapes returned UNKNOWN within 60–80 seconds in this model. The six-T shape admitted a 47-context support. Independent peeling finds pseudocubes in two of its three-input projections and none of its fifteen four-input projections. Its residual rank is exactly three. The full row-filling formula timed out after 90 seconds. A smaller formula that counts actual three-input even indicators on each cut refutes it. For each cut every particular nonzero array may occur at only one complementary context, and the total slice dimension is at most eight. This refutation settles that support. [47 contexts](search/six_TTTTTT_support.json) · [Line-space verifier](search/fill_line_spaces.py) · [Four six-residual proofs](search/six_proofs.json)

All proof bundles regenerate their own formulas before replay. To test the weak support, the whole-shape TBBBBB exclusion, and the 47-context obstruction separately, use the following generators.

```sh
python search/projected_forcing.py TBBBBB search/six_TBBBBB_support.json
python search/residual_relaxation.py TBBBBB /tmp/slt-six.cnf --project-cost --cut-caps --residual-rank
python search/fill_line_spaces.py TTTTTT search/six_TTTTTT_support.json /tmp/slt-lines.cnf
python search/replay_support_proofs.py /path/to/drat-trim --six-inputs
```

Page 19 proves the slice bound for any number of dimensions above the number of distinguished inputs. In 1,774 of the 1,880 (1,1) profiles, at least one side has an injective ternary–quaternary pair. Its pure cycle space has dimension six. The other 106 have only one injective input per side. In that case at most two complementary contexts can carry a pure-label pair across all four corners of a fixed residual rectangle. An exact one-pure-ternary marginal generator includes this constraint. The five six-residual shapes tested with it each returned UNKNOWN at 50 seconds. [One-pure-input model](search/single_pure.py) · [Research note, p. 19](ds_product_witnesses.pdf#page=19)

The next two-pure target is TTBBBB, which occurs in 207 surviving profiles. The 47-context all-T example suggests enforcing independence of actual line spaces while choosing the residual support. For the (1,1) profiles, the ternary–quaternary pair gives a separate route. The cases with five or more joint labels at one input lie beyond this profile table.

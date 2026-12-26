from pathlib import Path
src=Path('baseline/laptop_search.md').read_text()
i=src.index('An eight-input witness')
j=src.index('[Original COLT',i)
src=src[:i]+'''An eight-input witness requires **five or more joint labels at an input with two noninjective projections**, **at least four nonbinary positions in each factor** and **at least 2,560 rows**. No four-label profile survives. The unrestricted seven-versus-eight question remains open. '''+src[j:]
i=src.index('## What the proof eliminates')
src=src[:i]+'''## The four-label theorem

The [13-page proof](four_label_bound.pdf) and [LaTeX source](four_label_bound.tex) give a short route that uses no solver or proof archives. The [full research note](ds_product_witnesses.pdf#page=66) gives the alphabet argument, with the [new volume bound](volume_four.pdf) applied separately.

Run the following checks from this directory. Only the first is required. It uses Python 3.10 or later with the standard library. The second is an optional C++20 cross-check.

```sh
python search/four_label_bound.py
c++ -O3 -std=c++20 search/star_unions.cpp -o /tmp/ds-unions
/tmp/ds-unions
```

The [Python program](search/four_label_bound.py) verifies two binary cube facts and [eleven positive integer combinations](search/four_label_weights.json) using 925 inequalities. The [four-graph lemma](four_label_bound.pdf#page=5) proves the restriction on two active stars at arbitrary tag sizes. The [graph program](search/star_unions.cpp) tests it on tag sets of at most four vertices. It checks 484 final arrays with zero survivors. [A second implementation](search/two_stars.cpp) starts with the four individual graphs and reaches the same conclusion.

The earlier search archives are retained to reproduce the intermediate results. Their checks are independent of this short route. The [profile enumeration](search/normalize_profiles.py) records where each case was removed.

## Latest reductions

An injective marginal projection already distinguishes all joint labels at that input. One can replace the opposite labels by a constant and preserve the witness. At most two inputs can be injective into either factor. In general, if the product witnesses \\(d>s\\) inputs with the marginal dimensions summing to at most \\(s\\), at least \\(d-s+2\\) inputs have at least four joint symbols and neither marginal projection there is injective. [Proof, pp. 1–2 and 20](ds_product_witnesses.pdf#page=1)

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

- In a witness on \\(2a+b-1\\) positions at marginal dimensions at most \\(a,b\\), with \\(a\\ge 2\\), two private levels of a ternary first marginal must have the same partner label. The proof compares the deletion losses of two slices with the number of residual rows missing at the third level. This rules out 832 of 849 reduced four-label profiles, including every position with intersecting doubled pairs or a binary and a ternary marginal. [Proof, pp. 66–67](ds_product_witnesses.pdf#page=66)
- Six disjoint doubled pairs with two constant positions in one factor are impossible whenever the product of the other two alphabet sizes, each decreased by one, is at most nine. At a row with five moves the cycles at different partner patterns must be linearly independent. This limits how many supports can contain such rows. The last arithmetic step combines 61 inequalities. [Proof, pp. 62–65](ds_product_witnesses.pdf#page=62) · [Python checker](search/six_disjoint.py) · [Integer weights](search/six_disjoint_certificate.json)
- Eight positions cannot consist entirely of disjoint doubled pairs and binary squares, in any combination. The proof also gives 14 tests on one marginal at a time. Removing duplicated tests and applying each allowed erasure leaves 851 profiles. The 17 certificates use positive integer multiples of 1,567 inequalities in total. [Proof, pp. 57–61](ds_product_witnesses.pdf#page=57) · [Standalone Python checker](search/sign_counts.py) · [Integer certificates](search/sign_certificates.json)
- Under the four-label cap, any factor with exactly four nonbinary positions must use all four remaining positions as bits. The three-bit result uses 1,902 unions of ordinary words. A direct grid check handles 3,781 of the 3,804 budgets and separate refutations handle the remaining 23. A second archive covers the 18 ternary grids even without mandatory moves on either grid axis. [Proof, pp. 54–56](ds_product_witnesses.pdf#page=54) · [Grid checker](search/mixed_three.cpp) · [Proof verifier](search/mixed_three.py) · [Relaxed formulas](search/mixed_three_relaxed_proofs.json) · [Relaxed proofs](search/mixed_three_relaxed_proofs.tar.xz)
- Seven disjoint doubled pairs together with one binary square are impossible. The proof bounds the size and number of moves in the intersection of the two bit slices. [Proof, pp. 51–53](ds_product_witnesses.pdf#page=51)
- When both ternary projections double disjoint pairs at all eight inputs, rows with five moves force full binary cubes in the other factor. Counting how many rows these cubes need as neighbors contradicts a dimension bound. The closest case requires at least 336 incidences and allows at most 335. [Proof, pp. 47–50](ds_product_witnesses.pdf#page=47) · [Short integer check](search/check_disjoint.py)
- With four nonbinary positions and two bits, even a single ternary position is impossible. The other three alphabet sizes are arbitrary. A count using cycle spaces on pairs that include the ternary position reduces the proof to six local unions. Four follow from integer weights and two from a small grid search. [Proof, pp. 44–46](ds_product_witnesses.pdf#page=44) · [Standalone integer checker](search/mixed_two.cpp)
- The unrestricted four-position theorem uses all three tags together. Counting shattered pairs and triples limits the sum of the three alphabet sizes to ten. A sharper inequality on three-by-three grids rules out both remaining size patterns, (3,3,3) and (3,3,4). The verification checks 9,062 unions and 51,180,414 possible layers by integer arithmetic. It is independent of the earlier SAT cases. [Proof, pp. 38–43](ds_product_witnesses.pdf#page=38) · [Checker](search/five_bit_charge.cpp) · [Prices](search/five_bit_prices.txt) · [Sharp local example](search/check_charge_example.py)
- With exactly three nonbinary positions in one marginal, all five other positions must have two labels in that marginal. The opposite factor cannot be injective at any position. This restriction allows unrestricted tag alphabets. Of the 65,535 nonempty four-bit sets, the only eight surviving one-triple candidates are faces, which the forest argument excludes. [Proof, pp. 29–30](ds_product_witnesses.pdf#page=29) · [Python checker](search/check_four_bits.py)
- With five bits and three nonbinary tags, the dimension is at least four if two tags have three labels and require a move at two specified labels. The other tag has no alphabet cap. The enumeration gives 777 possible sets for the least expensive tag value. Of these, 774 are excluded locally. Two need six extension checks, and the last shape fails in every one of 2,421,824 candidate triples. [Proof, pp. 31–33](ds_product_witnesses.pdf#page=31) · [Enumeration](search/five_bit_planes.cpp) · [Formulas](search/five_bit_search.py) · [Manifest](search/five_bit_proofs.json) · [Proofs](search/five_bit_proofs.tar.xz)
- The remaining three-tag case has two injective quaternary tags and one ternary tag. At two different values of a tag, the other tag pairs shattering a given pair of bits overlap at most once. This restricts the two values together. The 154 refutations use this comparison and the same five-bit enumeration. [Proof, p. 34](ds_product_witnesses.pdf#page=34) · [Manifest](search/five_bit_quaternary_proofs.json) · [Proofs](search/five_bit_quaternary_proofs.tar.xz)
- Without a cap on joint labels, a marginal with three nonbinary inputs still needs at least two with four or more marginal labels. The proof removes the private-label assumptions from the earlier ternary test. The 873 refutations handle the local exclusions and most extensions. Pairwise intersection and deletion leave only six triples of label sets to test directly, and all fail. [Proof, pp. 35–37](ds_product_witnesses.pdf#page=35) · [Enumeration](search/five_bit_axes.cpp) · [Formulas](search/five_bit_ternary.py) · [Manifest](search/five_bit_ternary_proofs.json) · [Proofs](search/five_bit_ternary_proofs.tar.xz)
- The five remaining shapes with a pure ternary pair split into 25 cases. The new archive contains a checked refutation for each. The 25 formulas have 4,069,567 variables and 43,337,900 clauses altogether. [Proof, p. 21](ds_product_witnesses.pdf#page=21) · [Manifest](search/ternary_pair_proofs.json) · [Proofs](search/ternary_pair_proofs.tar.xz)
- A marginal with exactly four ternary and two binary nonconstant inputs cannot meet both the required moves and the rank bound. Four further refutations cover the normalized cases. [Proof, p. 22](ds_product_witnesses.pdf#page=22) · [Generator](search/six_marginal.py) · [Manifest](search/six_marginal_proofs.json) · [Proofs](search/six_marginal_proofs.tar.xz)
- Consider a construction with six ordinary inputs and two arbitrary tags where each marginal row differs from reference labels at most three times on the ordinary inputs. Every realized triple of differences needs an ordinary input with four or more marginal labels. In addition, all three inputs of a realized triple need at least three labels. Every tag cycle must have two layers with different sets of positive triples. These last two restrictions allow arbitrary alphabets. [Counting and path arguments, p. 28](ds_product_witnesses.pdf#page=28) The tag enumeration gives the same answer with or without symmetry reduction. [Proof, pp. 23–24](ds_product_witnesses.pdf#page=23) · [C++ checker](search/check_two_tags.cpp)
- For any \\(d>s\\), a product witness has at least \\(\\frac72\\,2^d 2^{d-s-1}\\) rows. The induction uses a parity constraint on moves at a fixed joint label and enumerates three-input projections with a strict limit of 28 cells. There are 54,465 projections after the component tests and 38 after assigning compatible tables. They all give an even subset, which is impossible. Retaining equivalent layer multisets gives 182,751 projections and 69 after assigning tables. [Proof, pp. 25–27](ds_product_witnesses.pdf#page=25) · [Python checker](search/check_volume.py)

## Earlier steps in the reduction

'''+src[src.index('A profile specifies both marginal labels'):]
src=src.replace('Pages 3–4 give the general lower bounds of 1,280 witness rows, or 1,600 if any input takes five joint values.', 'Pages 3–4 give an elementary intermediate bound of 1,280 witness rows, or 1,600 if any input takes five joint values.')
i=src.index('python check_profiles.py --export-frontier')
src=src[:i]+'''c++ -O3 -std=c++20 search/mixed_three.cpp -o /tmp/slt-mixed-three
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
'''+src[i:]
src=src.replace('## The six-quaternary frontier','## The earlier 3,063-profile search')
src=src.replace('The surviving [3,063 profiles]','The intermediate [3,063 profiles]')
src=src[:src.index('The next two-pure target is')]+'''All five of the two-pure shapes from this batch are now excluded by the 25-case verification on page 21. The four-label theorem covers this entire batch. Any construction must now use a larger joint alphabet somewhere.
'''
src=src.replace('## Latest reductions',Path('seven.md').read_text()+Path('parity.md').read_text()+'## Latest reductions')
src=src.replace('## The four-label theorem',Path('vol_summary.md').read_text()+'## The four-label theorem')
src=src.replace('## A lower bound of 2,560 rows',Path('tag_summary.md').read_text()+'## A lower bound of 2,560 rows')
src=src.replace('## A two-tag construction',Path('orbit_summary.md').read_text()+'## A two-tag construction')
src=src.replace('## An alphabet-independent symmetry obstruction',Path('cycle_summary.md').read_text()+'## An alphabet-independent symmetry obstruction')
src=src.replace('## A sharp construction',Path('det_summary.md').read_text()+'## A sharp construction')
src=src.replace('## A determinant for label symmetries',Path('link_summary.md').read_text()+'## A determinant for label symmetries')
src=src.replace('## A square complex for six-input marginals',Path('sw_summary.md').read_text()+'## A square complex for six-input marginals')
src=src.replace('## Two pairs of slots and a private input',Path('diag_summary.md').read_text()+'## Two pairs of slots and a private input')
src=src.replace('## A finite realization theorem',Path('shift_summary.md').read_text()+'## A finite realization theorem')
src=src.replace('## A sharp obstruction for independent shifts',Path('shift3_summary.md').read_text()+'## A sharp obstruction for independent shifts')
src=src.replace('## A single shift on three inputs',Path('lifts_summary.md').read_text()+'## A single shift on three inputs')
src=src.replace('## Finding labels by linear equations',Path('three_summary.md').read_text()+'## Finding labels by linear equations')
src=src.replace('## Three tags on two ordinary inputs',Path('marks_summary.md').read_text()+'## Three tags on two ordinary inputs')
src=src.replace('## Squares forced by a spanning family',Path('vpri_summary.md').read_text()+'## Squares forced by a spanning family')
src=src.replace('## Two tags and one private input',Path('choice_summary.md').read_text()+'## Two tags and one private input')
src=src.replace('## A seven-input product with many choices',Path('paths_summary.md').read_text()+'## A seven-input product with many choices')
src=src.replace('## Two private inputs and parallel paths',Path('load_summary.md').read_text()+'## Two private inputs and parallel paths')
src=src.replace('## Ranks on three-input pseudocubes',Path('pnet_summary.md').read_text()+'## Ranks on three-input pseudocubes')
src=src.replace('## Cycles at two private inputs',Path('cline_summary.md').read_text()+'## Cycles at two private inputs')
src=src.replace('## When each ordinary word carries a private cycle',Path('shar_summary.md').read_text()+'## When each ordinary word carries a private cycle')
src=src[:src.index('For two classes of ordinary')]+'For ordinary DS dimensions three and three, the sharp product dimension is **eight**. '+src[src.index('An eight-input witness'):]
src=src.replace('The unrestricted seven-versus-eight question remains open. ', '')
src=src.replace('## Two switches with a shared color',Path('sharp_summary.md').read_text()+'## Two switches with a shared color')
src=src.replace('## Two switches with a shared color',Path('exp8_summary.md').read_text()+'## Two switches with a shared color')
src=src.replace('## An explicit square on eight inputs',Path('lean_summary.md').read_text()+'## An explicit square on eight inputs')
src=src.replace('## Formal proof in Lean',Path('many_summary.md').read_text()+'## Formal proof in Lean')
src=src.replace('## Formal proof in Lean',Path('powers_summary.md').read_text()+'## Formal proof in Lean')
src=src.replace('## Formal proof in Lean',Path('cross_summary.md').read_text()+'## Formal proof in Lean')
src=src.replace('## Formal proof in Lean',Path('sparse_summary.md').read_text()+'## Formal proof in Lean')
src=src.replace('## Formal proof in Lean',Path('caps_summary.md').read_text()+'## Formal proof in Lean')
src=src.replace('## Formal proof in Lean',Path('grid_summary.md').read_text()+'## Formal proof in Lean')
src=src.replace('## Different marginal and product ranks',Path('alph_summary.md').read_text()+'## Different marginal and product ranks')
src=src.replace('## Compression on arbitrary alphabets',Path('corner_summary.md').read_text()+'## Compression on arbitrary alphabets')
src=src.replace('## Compression on arbitrary alphabets',Path('profile_summary.md').read_text()+'## Compression on arbitrary alphabets')
src=src.replace('## Every classical compression width between the endpoints',Path('aw_summary.md').read_text()+'## Every classical compression width between the endpoints')
src=src.replace('## Every classical compression width between the endpoints',Path('fc_summary.md').read_text()+'## Every classical compression width between the endpoints')
src=src.replace('## All compression widths of independent products',Path('jw_summary.md').read_text()+'## All compression widths of independent products')
src=src.replace('## Powers of one fixed class',Path('win_summary.md').read_text()+'## Powers of one fixed class')
src=src.replace('## Moving windows and exact delays',Path('gate_summary.md').read_text()+'## Moving windows and exact delays')
src=src.replace('## An eighth power of dimension nineteen',Path('axis_summary.md').read_text()+'## An eighth power of dimension nineteen')
src=src.replace('## A shorter proof of the compression classification',Path('erase_summary.md').read_text()+'## A shorter proof of the compression classification')
src=src.replace('## Compression with finite labels and total functions',Path('rect_summary.md').read_text()+'## Compression with finite labels and total functions')
src=src.replace('## When the two query inputs need to interact',Path('quad_summary.md').read_text()+'## When the two query inputs need to interact')
Path('project/laptop_search.md').write_text(src)

## Powers of one fixed class

[The powers paper](ds_powers.pdf) and [LaTeX source](ds_powers.tex) show that a **fixed finite class** of dimension d ≥ 2 has limiting rate strictly less than 2d−1. For a class with at most n inputs or n+1 functions the shortfall per factor is at least (d−1) exp(−(n−d)/(d−1)). The proof counts intersections of the sets of possible moving factors with arbitrary subsets of factors.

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

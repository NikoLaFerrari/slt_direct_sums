## An eighth power of dimension nineteen

[The three-color construction](gated_pairs.pdf) and [LaTeX source](gated_pairs.tex) give a dimension-two class of 123 functions on 12 inputs with seventh power dimension 17 and **eighth power dimension 19**. The resulting list of dimensions for one class of dimension two is complete through power eleven and at thirteen. For r = 2,…,11 and r = 13 the list consists of r, r+1 and every integer from 2r to 3r−1.

For every integer k ≥ 2 the paper determines every power. With r = (2k+3)q + s, 0 ≤ s < 2k+3, the loss from 3r is 4q + 2⌊s/(k+1)⌋ + min(2, s mod (k+1)). The limiting rate is 3−4/(2k+3). [The direct tests](search/gated_pairs.py) include every triple projection for k = 2, 3, 4 and 10,800 local move checks that lift to an eighth-power witness of 481,579,499,520 rows. The general results have written proofs.

~~~sh
python -B search/gated_pairs.py
~~~

## Ranks on three-input pseudocubes

[Line sums and three-input layers](line_sums.pdf) and [the source](line_sums.tex) prove that the dimension of the span of functions of one input is at most max(N/2, (5N−8)/9) on a connected three-input pseudocube of N rows. Trees with binary cubes attached attain the second term for N = 9r+16 with r positive. In particular 25 rows can give rank 13. When every row belongs to an inclusion-minimal pseudocube the upper bound is N/2. All these estimates hold over any field. The note gives a sharp bound on a sum of ranks in arbitrary dimension as well.

The application tests any proposed marginal with three additional inputs and at most two nonzero ordinary slots per row. In particular, if its layers at occupied pairs are covered by minimal pseudocubes and the number of pairs is even at every triple without the all-zero word, some pair at some triple must lack both corresponding singletons. Pages 12 and 13 state the alternatives when these assumptions are removed. This is a restriction on a construction, leaving the unrestricted maximum at seven or eight.

[The checker](search/line_sums.py) verifies the examples by exact elimination and deletion, including both local tables from [Two tags and one private input](private_input.pdf).

~~~sh
python search/line_sums.py
python search/line_sums.py --test
~~~


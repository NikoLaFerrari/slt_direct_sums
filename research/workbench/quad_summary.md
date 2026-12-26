## A twelfth power of dimension 29

[The four-color construction](four_color_pairs.pdf) and [source](four_color_pairs.tex) give a dimension-two class of 196 functions on 18 inputs with powers P₁₁ = 27 and **P₁₂ = 29**. Together with the earlier results, the possible dimensions at every power r from 2 through 13 are exactly r, r+1 and all integers from 2r to 3r−1. Pages 6–8 give a general upper bound for the multigraph construction and rule out equality when each vertex of maximum degree has at most one neighbor at maximum multiplicity, under the stated degree assumptions.

The proof is written. [The test](search/four_color_pairs.py) checks all 816 triples and the 110,592 local moves for the eleven-factor witness, plus a separate binary square on the twelfth factor.

~~~sh
python -B search/four_color_pairs.py
~~~


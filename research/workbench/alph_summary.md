## What an extremal power needs

[The sparse powers paper](sparse_powers.pdf) and [LaTeX source](sparse_powers.tex) give tight costs for dimension-two classes whose functions differ from a common reference on at most three inputs each. To reach 3r−1 at power r ≥ 3 requires **exactly 2r+1 inputs at minimum**, order r² functions and **order √r labels**. The lower bounds apply to every factor even when the factors differ. One construction meets all three orders simultaneously, using a 19-row table with one singleton line. A second bound gives the tradeoff when one distinguished input can have more labels than the others.

At this radius, the best limiting rate with n inputs or n functions falls short of three by order 1/n. A fixed alphabet still permits limiting rate three. The radius assumption is important. The unrestricted cost of exact maxima on a fixed alphabet remains open here.

The [finite checks](search/sparse_powers.py) use the assignment enumerator from [many_factors.py](search/many_factors.py). They include all 1,796,352 moves at r=3, all 1,140 triples at r=10 and two asymmetric choices of the label counts at r=7. The proofs are written and independent of these checks.

~~~sh
python -B search/sparse_powers.py
~~~



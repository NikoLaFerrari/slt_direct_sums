## Different marginal and product ranks

[The higher-rank paper](cross_rank_ds.pdf) and [LaTeX source](cross_rank_ds.tex) study DS at rank k on the first side, rank ℓ on the second and rank q on the product. For k,ℓ ≥ 2 and kℓ < q+1 ≤ 2kℓ−max(k,ℓ), marginals of dimensions a,b realize every value from the minimum through **a+b+min(a,b)**. For all q ≥ kℓ a restriction to disjoint groups of positions gives **m+1 ≤ (a+1)(b+1)**. In particular at a=b=1 the maximum in the displayed construction range is three. [Lean proof](lean/RankUpper.lean) and [offline check](lean/check_rank.sh). Whether larger values are possible for general a,b remains open.

Pages 12–13 show that the six-label construction at k=ℓ=2, a=b=1 is optimal among classes in which every row in both factors uses a designated label on at least one of the same two positions, with two designated choices per position. This restriction leaves the alphabets unrestricted. Pages 14–15 give a weighted test for a proposed marginal and [a 60-row example](search/rank_barrier.py) in which the test rules out every partner of the prescribed dimension.

In the mixed case k=1, ℓ ≥ 2 and ℓ ≤ q ≤ 2ℓ−2, the maximum is **2a+b−1** whenever 1 ≤ a ≤ b+1. A many-factor construction and a sharp mixed regime appear on pages 8–10. [Three-input tests](search/rank_blocks.py) and [transfer tests](search/rank_transfer.py) check finite examples. The largest test counts the completions in each line of a 46,834,832,448-row selection using the partition into Cartesian products.

~~~sh
python search/rank_blocks.py
python -B search/rank_transfer.py
python -B search/rank_barrier.py
~~~

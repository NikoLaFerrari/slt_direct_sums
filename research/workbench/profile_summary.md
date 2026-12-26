## Compression on repeated tasks

[Powers of a compression class](compression_powers.pdf) and [LaTeX source](compression_powers.tex) determine the sharp simultaneous bounds given all single and pair widths, including all squares. With binary marginal widths the largest width of a product is the number of cliques, counting the empty clique, in the graph connecting two positions when their pair width is four. Pages 5–11 show how to realize profiles given by finite sets of words whose membership is determined by pairs.

If B(H) = 2 and the square has width at most three, the only possible power sequences are **1 + min(r,M)**, for any positive integer M or infinity. All occur on binary partial classes with linear local covers. The general formula on pages 12–14 applies when pair lists can be chosen to be forests.

For arbitrary finite width let a be the integer exponential rate and u(r) the width on the rth power divided by a^r. Then **u(r) converges to a finite limit or is at least 1 + r/a for every r**. Every real polynomial exponent at least one is attainable, even on a binary alphabet with a=1. A fixed class can have two different lower and upper polynomial exponents. The final pages prove the full range of pairs.

[The finite checks](search/compression_powers.py) cover 642,832 tests of row and column restrictions, all 65,535 nonempty families of four-bit words and 980 ternary downsets. The proofs use the coloring results from [the width-three paper](width_three.pdf) and have not been formalized in Lean.

~~~sh
python -B search/compression_powers.py
~~~


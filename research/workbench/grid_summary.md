## Graph dimension and repeated products

[Graph dimension of powers](graph_powers.pdf) and [LaTeX source](graph_powers.tex) address the graph part of COLT Question 6. With base-two logarithms, the maximum graph dimension at power r of a class of graph dimension d ≥ 1 is **rd(log r + log log r + O(1))**. For each d one fixed countable binary class attains this estimate.

For graph dimension one, take any reference function and group functions by the inputs where they disagree with the reference. The sets of functions disagreeing at a given input are nested or disjoint. Theorem 2 gives the full growth classification from this structure. The singleton example grows as r log r + O(r). The indicators of the empty set, star centers and each center with one leaf have the extra r log log r term. Proposition 6 gives exact maxima three and six for powers two and three.

Pages 15–19 give the transition at fixed edge length for periodic cubes and separate the second terms for periodic boxes and cubes. [The finite checker](search/graph_powers.py) verifies the small cases and tests intermediate estimates. The seven-position exclusion in Proposition 6 uses its finite enumeration. The asymptotic proofs are analytic. These results have not been formalized in Lean.

~~~sh
python -B search/graph_powers.py
~~~


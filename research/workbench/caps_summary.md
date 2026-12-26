## Compression on arbitrary alphabets

[Product bounds for list compression](compression_products.pdf) and [LaTeX source](compression_products.tex) introduce β. Keep the record and list budgets uniform, while allowing a different finite state set at each upper bound on the sample size. Write K for realizable PAC list width, B for compression width with a fixed state set, and P for polynomial local cover width.

* K ≤ β ≤ B, β multiplies exactly, and B(F ⊗ G) ≥ max(B(F)β(G), β(F)B(G)) even for infinite alphabets. If two factors of width two give width three, both must have β = 1. [The newer example](width_three.pdf) achieves it.
* Whenever one list size has finite DS dimension, finiteness of DS and Natarajan dimensions agrees at every list size. In particular DS₁ is O(DSₖ + N₁ log(2k)) when DSₖ is finite. The proof uses weighted list predictions and counting on a pseudocube. [Finite checks](search/list_prediction.py) test its density and counting inequalities.
* [The Lean proof](lean/Compression.lean) checks the product statements for B and β. A clean replay in leanchecker verified 545 declarations. The PAC and dimension comparisons and the following rate classification have written proofs.
* For finite-alphabet partial classes we determine the simultaneous functions of mixed products for K, β, P and the exponential growth rate of B. Even on a binary alphabet, P = K = 1 and β = B = 2 are compatible with linear local covers. Such a factor forces exact multiplication with every partner.

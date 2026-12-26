## Products of any finite number of factors

[The general proof](many_ds_products.pdf) and [LaTeX source](many_ds_products.tex) give the full range for arbitrary positive marginal dimensions. For r factors, put kᵢ = dᵢ−1, S = ∑ kᵢ and K = max kᵢ. The product dimensions attainable by finite examples are exactly the integers from **max(K+1, S)** to **r+2S−K**. The bounds apply to arbitrary classes of those dimensions.

Page 11 gives a **universal countable class U_d** for each d. Using these same classes maximizes all products simultaneously, for any number of factors and even unequal dimensions. In particular U_d attains **(2d−1)r−(d−1)** for every power r. Any finite maximizer for one power is a maximizer at every shorter power. The new ingredient is a transfer of an occupied tag between participants on page 5. The graph systems on pages 7–10 are the ones used in the two-factor proof.

[The Lean theorem](lean/Many.lean) checks both bounds for arbitrary total function classes, finite examples for every intermediate dimension and the maximum for each power. From the project directory, `bash lean/check_many.sh /path/to/lean-3.51.1-linux/bin` rebuilds from source and replays all 1,234 declarations. [AllProducts.lean](lean/AllProducts.lean) adds the universal classes, all shorter powers and the full interval for partial classes using fully defined traces. The independent replay of `bash lean/check_all_products.sh /path/to/lean-3.51.1-linux/bin` checked 1,475 declarations.

The [direct check](search/many_factors.py) expands a dimension-two example. For three copies it verifies all 20 marginal triple projections and all 1,046,784 required moves in a 130,848-row witness at eight positions.

~~~sh
python search/many_factors.py
~~~

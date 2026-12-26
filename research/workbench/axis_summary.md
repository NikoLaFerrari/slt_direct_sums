## A shorter proof of the compression classification

Start with [All product widths for list compression](compression_by_diagonals.pdf) and its [LaTeX source](compression_by_diagonals.tex). The proof of the complete projection criterion uses just the diagonal coloring lemma. At a stage for word set D, the visible label of mark ω at position i is ωᵢ. To decode a subset S of tracks, use the whole restriction of a mark to S as the hidden value. Pair relations are functional in one direction, so a single hidden value determines every visible letter. Each m-factor product in the examples uses at most m retained records and a finite state. The earlier proof is preserved in [all_widths.pdf](all_widths.pdf).

This is the compression version of the question. The [COLT direct-sums paper](https://proceedings.mlr.press/v247/hanneke24c.html) asks for **PAC list width** in Question 5. Wang's Theorem 5.1(b) answers the literal question. The compression version appears in [List Sample Compression and Uniform Convergence](https://proceedings.mlr.press/v247/hanneke24b.html), Appendix C, Question 6.

[DiagonalTables.lean](lean/DiagonalTables.lean) verifies simultaneous selection, independent public tables, survival and list size for all repetitions, conditional on the diagonal coloring lemma. The clean checker accepted 308 declarations. [CompressionProfile.lean](lean/CompressionProfile.lean) verifies necessity. The coloring lemma, ordered host and assembly have written proofs.

~~~sh
bash lean/check_diagonals.sh /path/to/lean-3.51.1-linux/bin
~~~

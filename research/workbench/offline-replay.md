# Offline result snapshot

For the list-compression question, start with [All product widths for list compression](compression_by_diagonals.pdf) and [Product widths for total classes on finite alphabets](finite_label_compression.pdf). The shorter proof uses only the diagonal coloring argument. The new Lean theorem ds.diagonal_tables verifies the simultaneous selection and decoder table argument assuming the stated coloring lemma. The host construction, the coloring lemma and the erasure argument have written proofs.

[Rectangular compression](rectangular_compression.pdf) proves the VC obstruction for any saving in powers and gives the joint profile for unrestricted and separate query menus. This is a written proof. Its additional checks are in search/rectangular_compression.py.

For ordinary DS dimension, start with [the general proof](many_ds_products.pdf), [the square proof](sharp_ds_products.pdf) and [the Lean guide](lean/README.md). [The explicit example](explicit_eight.pdf) has independent checkers in the search folder. This snapshot covers the main results. The full working index in laptop_search.md also links older notes in the original project.

Check the saved files from this directory using `sha256sum -c manifest.sha256`. To replay the proof without a network connection on x86-64 Linux, unpack the bundled official Lean 3.51.1 release into a fresh temporary directory.

~~~sh
binroot=$(mktemp -d)
tar -xzf lean-3.51.1-linux.tar.gz -C "$binroot"
bash lean/check_diagonals.sh "$binroot/lean-3.51.1-linux/bin"
bash lean/check_profile.sh "$binroot/lean-3.51.1-linux/bin"
bash lean/check_hidden.sh "$binroot/lean-3.51.1-linux/bin"
bash lean/check_rank.sh "$binroot/lean-3.51.1-linux/bin"
bash lean/check_compression.sh "$binroot/lean-3.51.1-linux/bin"
bash lean/check_all_products.sh "$binroot/lean-3.51.1-linux/bin"
bash lean/check_many.sh "$binroot/lean-3.51.1-linux/bin"
bash lean/check.sh "$binroot/lean-3.51.1-linux/bin"
~~~

The general and two-factor theorems, including the universal countable classes and the partial-function interval, are proved without invoking any solver. The checks of the explicit finite data are separate. See [the worked example](explicit_eight.pdf) and the original verification logs in logs/.

[A twelfth power of dimension 29](four_color_pairs.pdf) supplies the last value needed for the full power spectrum at marginal dimension two through r = 13. The upper bound has a written proof. Its finite checks include all 816 triples in the example.

[Three colors for the spare factors](gated_pairs.pdf) supplies the eighth power of dimension 19 and every exact power for the three-color family with rates 3−4/(2k+3). The proof is written, with local checks of the finite witness.

[Moving windows and exact delays](cycle_windows.pdf) gives two further explicit power formulas and a sharper sparse bound. It has written proofs and a separate test.

[Powers of one class](ds_powers.pdf) and [Product dimensions at different DS ranks](cross_rank_ds.pdf) extend the results. The Lean scripts verify the two-factor and arbitrary finite-product ordinary theorems. The higher-rank upper bound is also checked in Lean. The power results and higher-rank examples have written proofs and separate instance checks.

The separate paper [Compression rates for products and linear local covers](sparse_compression.pdf) contains the mixed-power growth theorem and a separation between local covers and constant-record compression. It is a written proof using two external combinatorial theorems listed in its bibliography.

[Product bounds for list compression](compression_products.pdf) gives a separate written proof for arbitrary alphabets and simultaneous growth rates for finite alphabets. The proof of the product inequalities and equality involving B and β also passed the Lean replay in check_compression.sh. The finite checks below test intermediate counting steps.

[Three corners without four](three_corners.pdf) gives a finite proof of the graph theorem used for compression. It uses a quantitative statement for agreement on an edge of a hypergraph, with the discrete checks in three_corners.py.

[Width three and the full compression spectrum](width_three.pdf) gives a written proof of the classical compression width range for products of two independent classes. The transfer of zeros is on pages 18–20. The finite checks for this draft are separate from the existing Lean results.

[All compression widths of independent products](all_widths.pdf) characterizes all attainable mixed widths using projections of finite word families. Its necessity proof and counting theorem passed the Lean checks in check_profile.sh and check_hidden.sh. The construction relies on the two written coloring theorems in width_three.pdf. The finite tests in all_widths.py include all possibilities for a first mark in the three-track example.

[Powers of a compression class](compression_powers.pdf) gives the classification when the marginal width is two and the square width at most three, sharp mixed-product bounds and the possible pairs of polynomial exponents. The construction uses the coloring results of width_three.pdf.

[Joint widths and gaps](joint_widths.pdf) gives a joint criterion for all four list widths and a sharp bound from pair restrictions. The additional results have written proofs.

[Graph dimension of powers](graph_powers.pdf) contains the graph-dimension classification and the periodic box and cube results. Its three-factor upper bound at marginal dimension one uses a finite enumeration in the first script below.

[The cost of extremal powers in sparse DS classes](sparse_powers.pdf) adds a written proof of the input, alphabet and function bounds at radius three. Its independent finite tests use the shared assignment enumerator.

~~~sh
python -B search/rectangular_compression.py
python -B search/erasure_widths.py
python -B search/three_corners.py
python -B search/width_three.py
python -B search/all_widths.py
python -B search/joint_widths.py
python -B search/compression_powers.py
python -B search/sparse_powers.py
python -B search/graph_powers.py
python -B search/explicit_eight.py
python -B search/many_factors.py
python -B search/power_tests.py
python -B search/matched_pairs.py
python -B search/delayed_pairs.py
python -B search/cycle_windows.py
python -B search/gated_pairs.py
python -B search/four_color_pairs.py
python -B search/rank_barrier.py
python -B search/rank_blocks.py
python -B search/rank_transfer.py
python -B search/list_prediction.py
~~~

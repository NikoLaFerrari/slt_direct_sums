## All compression widths of independent products

[The characterization](all_widths.pdf) and [LaTeX source](all_widths.tex) give a necessary and sufficient condition for all mixed widths of compression by a bounded number of labeled records and a fixed finite set of states. For each product there must be a set of words the size of its width, on the marginal alphabets, with every coordinate projection bounded by the width of the corresponding subproduct. Together with monotonicity and width one on the empty product this is sufficient.

The criterion gives a finite decision procedure for prescribing finitely many widths. All values from a through aʳ occur at the rth power of a width-a class. A binary partial class can have widths 2, 4, 7, 7, 7, … and a different one can have widths 2, 4, 7, 11, 16, … . Both use the same seven words for the third power.

The construction uses the three-corner and diagonal coloring results of [width_three.pdf](width_three.pdf). The [formal necessity proof](lean/CompressionProfile.lean) and [hidden-mark counting theorem](lean/HiddenCount.lean) have independent Lean replays. The realization argument remains a written proof. [The separate checks](search/all_widths.py) include all 20,736 candidate first-track assignments to eight words in the seven-word example and all 7,580 nonempty downsets of binary words of length five.

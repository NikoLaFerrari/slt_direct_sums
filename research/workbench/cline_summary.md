## When each ordinary word carries a private cycle

[Independent cycles on a line](cycle_lines.pdf) and [the source](cycle_lines.tex) give a rank test with arbitrary cycle lengths and no bound on the number of labels. It applies when the projection onto the ordinary inputs has dimension at most two, as happens whenever two fixed private labels on the same side occur over every ordinary word.

The all-six-cycle construction on the same two triples of private labels fails, even though its complete graph passes the previous obstruction. More generally, cycles of lengths four and six need binary rank at least five. Each private edge must belong to at least three distinct cycles in any such table, even with arbitrary lengths. The weighted test also applies after subdividing edges.

The 24-row example in the note is a minimal three-input pseudocube. The rank of its line-sum matrix is 24 over the binary field and 23 over the field of three elements. [The checker](search/cycle_lines.py) reproduces these ranks and tests the linear arguments.

~~~sh
python search/cycle_lines.py
python search/cycle_lines.py --test
~~~


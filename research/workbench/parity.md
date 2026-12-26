## The sharp size bound for parity

The [eight-page proof](parity_size.pdf) and [LaTeX source](parity_size.tex) give a separate result for arbitrary pseudocubes. If there is no nonempty subset with even cardinality on every line, at least \((43/16)2^d\) rows are necessary. A 43-row example attains the bound at \(d=4\). Below \(3\cdot2^d\), removing binary positions leaves four possible pairs of dimension and row count. They are \((4,43),(4,46),(5,93),(5,95)\). Every remaining position is ternary.

The consequence for products is on [pages 7 and 8](parity_size.pdf#page=7). At a joint symbol \(p=(u,v)\), suppose every alternative agrees either with one fixed first label \(x\ne u\) or one fixed second label \(y\ne v\). When the product dimension exceeds the sum of the two marginal bounds on the displayed witness, the slice at that symbol costs at least three times its binary minimum. In particular every symbol in a binary square has this property. The 43-row example itself gives no superadditivity.

The [size checker](search/parity_size.py) proves the sharp bound on its own. Its optional second run omits one symmetry reduction. The [classification checker](search/parity_spectrum.py) additionally verifies the list, uniqueness at the minimum and the level bounds used in the proof. All three commands use Python 3.10 or later with the standard library.

~~~sh
python search/parity_size.py
python search/parity_size.py --all-pairs
python search/parity_spectrum.py
~~~



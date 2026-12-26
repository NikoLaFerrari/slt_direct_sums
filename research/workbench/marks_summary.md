## Squares forced by a spanning family

[Squares forced by a spanning family](marked_squares.pdf) and the [LaTeX source](marked_squares.tex) give an alphabet-independent restriction on the graph of moves. Suppose all row functions are spanned by indicators on at most three inputs, with an input common to the indicators that are nonzero at each row. This is an extra condition. Page 3 proves it directly on the largest orbits when every such orbit has an internal move and the dimension is at most three.

With at least five moves at every row, the common input is unique and must change across the table. Every two edges across which it changes force at least one square. In the corresponding dimension-two setting, the extra condition is impossible even without assuming a symmetry group.

[The checker](search/marked_squares.py) computes the rank for proposed marks and verifies the graph counts. Its self-test compares 100 ranks by separate elimination and checks the counting identities on 256 graphs.

```sh
python search/marked_squares.py --test
```


## Three tags on two ordinary inputs

[Three tags on two ordinary inputs](three_tags.pdf) and the [LaTeX source](three_tags.tex) give a dimension-three table with both ordinary moves at every row and all three tag moves when the ordinary labels are nonzero. The smallest displayed example has 1,536 rows. The construction works for any finite group of order at least two. Theorem 5 rules out turning this particular table into an eight-input marginal by adding just one varying input, even if some old rows are discarded.

The [checker](search/three_tags.py) rebuilds the table from two copies of a 98-row example and verifies the argument on the 192 base words. Its test also expands the examples for the cyclic groups of order two and three and the permutation group on three letters. The [search](search/coset_moves.py) is complete for any fixed base table and prescribed moves in the group model of pages 2–3.

```sh
python search/three_tags.py --test
python search/coset_moves.py --test
python search/coset_moves.py --example > /tmp/three-example.json
python search/coset_moves.py /tmp/three-example.json
```


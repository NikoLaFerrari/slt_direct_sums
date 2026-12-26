## Finding labels by linear equations

[Linear equations for DS constructions](linear_lifts.pdf) and the [LaTeX source](linear_lifts.tex) give a complete search on a prescribed graph of moves when each edge adds a binary vector. Every assignment of such increments is covered regardless of vector dimension. The number of graph vertices is unrestricted. A search failure on one graph does not settle other graphs.

The [solver](search/linear_lifts.py) finds a 256-row dimension-two class from a 16-vertex graph. Two copies yield a pseudocube on five paired inputs with 32,768 rows. The test compares the search with all subspaces for 120 small graphs and checks 218 lifts by explicit expansion.

```sh
python search/linear_lifts.py --test
python search/linear_lifts.py --example > /tmp/linear-example.json
python search/linear_lifts.py /tmp/linear-example.json --rows 10000
```

For a product, use the same graph with separate lists of silent edges. Page 6 gives the format. A search that hits the optional `--limit` reports an unknown result.


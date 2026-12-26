## A sharp obstruction for independent shifts

[Two independent shifts in a DS table](independent_shifts.pdf) and the [LaTeX source](independent_shifts.tex) prove that a table of dimension at most three with independent cyclic shifts on two disjoint sets of at least two inputs each has **average activity below four in every nonempty subtable**. Other inputs can be stationary. This excludes the entire family as marginals for seven or eight inputs at dimensions three and three. The proof extends to Latin squares. Page 3 gives the weighted forest inequality without a symmetry assumption.

The [checker](search/independent_shifts.py) verifies the sharp example on eight inputs and the weighted inequality on 50 subtables. At modulus 10 the example has 4,700 rows, minimum activity three and dimension three. The average approaches four as the modulus grows.

```sh
python search/independent_shifts.py
```
For a full cyclic table with no stationary inputs use `FILE --split k --moduli m n` with a JSON list of rows. The first k entries of each row must be residues modulo m and the others residues modulo n.


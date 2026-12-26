## A determinant for label symmetries

The [proof](orbit_determinant.pdf) and [LaTeX source](orbit_determinant.tex) allow any number of row orbits and arbitrary label sets. Under permutations fixing all inputs, a finite table of dimension two with at least three moves per row has a row without an internal move. This applies to each participating marginal of a five-input product at dimensions two and two.

At dimension three and five moves per row, if every row in the largest orbits has an internal move, the signed incidence matrix between largest orbits and their full-size projections on triples must have determinant $+1$ or $-1$. No pair of inputs can distinguish all rows of any largest orbit. This rules out two-tag constructions of the [form on page 8](orbit_determinant.pdf#page=8) including some dependent tags. [Pages 10–12](orbit_determinant.pdf#page=10) give a matching criterion and a generalization to partitions requiring no group action. The unrestricted seven-versus-eight question remains open.

Run `python search/orbit_determinant.py --test` for the partition checks on the two five-input examples and small independent tests.



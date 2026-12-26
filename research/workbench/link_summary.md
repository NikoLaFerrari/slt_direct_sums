## A square complex for six-input marginals

The [six-input note](six_input_cycles.pdf) and [LaTeX source](six_input_cycles.tex) treat a possible eight-input witness with two private inputs on each side. In either six-input marginal, group the inputs as (p,a,b) and (q,c,d) with p,q private. **The two triple projections cannot both have at most two rows per line.** This holds for every grouping of the four shared inputs, for arbitrary alphabets and cycle lengths. A count on a product of two cycles forces an even collection of squares, hence dimension at least four.

[Page 7](six_input_cycles.pdf#page=7) gives a test for thicker projections. [Pages 8–12](six_input_cycles.pdf#page=8) treat simple pairs, short cycles under a local hypothesis and a directed graph test. The [checker](search/square_parity.py) can extract a parity certificate from a candidate in the input order above.

```sh
python search/square_parity.py --test
```



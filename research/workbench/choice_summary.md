## A seven-input product with many choices

[The note](choice_cubes.pdf) and [LaTeX source](choice_cubes.tex) give a family of three-input tables with 28m+2 rows and 2^m minimal pseudocubes, all having identical projections to any two inputs. No nonzero weights can sum to zero on all lines, even in an arbitrary abelian group.

For m at least two the construction gives two factors of dimension three with 140m rows each. Their seven-input product has an explicit largest pseudocube of 16(28m)² rows. Against a factor of dimension b at least two, the maximum product dimension for this fixed first factor is exactly b+4. The example reaches the known lower bound seven. Page 7 explains why copying these choices onto two occupied slots cannot reach eight. Pages 8 and 9 give a formula for the dimension after adding three inputs subject to arbitrary choices over the old rows.

[The checker](search/choice_cubes.py) verifies the block, the exact product cores, and the dimension formula on small examples.

~~~sh
python search/choice_cubes.py
python search/choice_cubes.py --test
~~~



## Two pairs of slots and a private input

[Moving a label between two input slots](switch_graphs.pdf) and its [LaTeX source](switch_graphs.tex) give a construction that turns any table satisfying the conditions on pages 6–7 into an eight-input witness. The dimension test is exact for this construction. The table still has to be found. The four-input starting table on page 9 works before adding the last input, but the cycle spaces prove it cannot be extended by any coloring.

The one-pair version gives a **32-row class of dimension two** whose square has a **512-row pseudocube on five inputs**. The 16-row starting table is the unique smallest one for that rule. The [checker](search/switch_graphs.py) verifies both examples and tests the projection equivalence independently on random tables.

```sh
python search/switch_graphs.py --test
```



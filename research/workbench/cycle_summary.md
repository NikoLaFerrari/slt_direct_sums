## A sharp construction with three shared inputs

The [eight-page proof](cycle_products.pdf) and [LaTeX source](cycle_products.tex) give an infinite family of five-input product witnesses for two classes of dimension two. Each marginal is constant at one input. At the other three shared inputs, all pairs of labels occur. At size parameter 10 the two tables have 240 rows apiece and the full product core has 51,200 rows. The fraction retained tends to one as the parameter increases.

For any marginal dimensions $a,b\ge2$, exactly three positions with at least four joint symbols and two noninjective projections are enough for a witness of length $a+b+1$. This attains the lower bound on page 1 of the consolidated note. [Page 5 of the construction](cycle_products.pdf#page=5) gives a sufficient criterion for an eight-input witness. The [last three pages](cycle_products.pdf#page=6) prove that a direct extension to three or more independent cycles cannot satisfy the required activity at the target dimension.

```sh
python search/cycle_products.py
```

The program verifies the formulas on several sizes. It also checks every joint line directly for the 51,200-row example.



## Every classical compression width between the endpoints

[Width three for independent factors and the full compression spectrum](width_three.pdf) and [LaTeX source](width_three.tex) give a construction for Wang’s independent width-three question and its generalization. For any marginal widths a,b all integers from **max(a,b) through ab** occur as the product width w. The selected examples have pure power widths a and b at every positive multiplicity, and mixed power width w whenever both factors occur. In particular one binary partial class has successive widths **2, 3, 3, 3, …**. Completion by private labels gives total classes. The partial examples can have linear single-label covers on finite restrictions.

For a first reading, pages 3–6 explain the finite coloring results and how one graph pair per ordered pair of sites handles the information in retained records. Pages 7–11 prove the compression assertions conditional on the coloring results. The main new probability argument is on pages 14–22, especially the transfer of zeros on pages 18–20. Pages 23–25 give the separate construction for repeated factors.

[Finite checks](search/width_three.py) test 12,587,125 parameter choices, 88,073 deletion patterns, a four-by-four coloring example, all four-bit word families, 33,866 Walsh eigenvalues and 92,624 implications for supports. **The theorem has a written proof.** The finite checks do not replace the limit argument and the earlier Lean compression theorem does not include this construction.

~~~sh
python -B search/width_three.py
~~~


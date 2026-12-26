## Joint widths and gaps in list compression

[The joint criterion](joint_widths.pdf) and [LaTeX source](joint_widths.tex) specify exactly which four profiles of PAC, local covering and the two compression widths occur on all finite independent products. Page 7 gives a finite decision method. Pages 9–11 prove a sharp bound on word families with prescribed sizes of pair projections.

If B(H) = h+1 and β(H) = h, a square of width h(h+1) forces every power to have the minimum width (h+1)h^(r−1). Any larger square increases this by at least h^(r−2). With B(H) = 3 and β(H) = 2, the possible widths for three copies are **12 and 14 through 27**. Pages 13–14 give the full third-power formula.

[Finite tests](search/joint_widths.py) include 2,730 candidate cube widths and all 59,049 partial orientations of the complete graph on five vertices. The classification and sharp word bound have written proofs.

~~~sh
python -B search/joint_widths.py
~~~


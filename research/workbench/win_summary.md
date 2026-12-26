## Moving windows and exact delays

[The moving-window paper](cycle_windows.pdf) and [LaTeX source](cycle_windows.tex) give finite classes of DS dimension two with the exact profiles **2r+⌊r/t⌋** and **3r−⌈r/t⌉** for every choice of t ≥ 2. Thus the first gain over 2r can occur exactly at any prescribed power and the first t powers can also be the only ones attaining the general maximum. The first example takes just fourteen labels even for large t.

Pages 9–11 improve the rate bound for all classes of radius three with at most N inputs or functions to **3−2/(N−1+⌊(N−2)/2⌋)**. Pages 12–13 give the full attainable dimensions at powers 6, 7, 9 and 10 for one class of dimension two.

[The window tests](search/cycle_windows.py) include 837 proper projections and all 2,688,728 representative moves at the third power. These are written proofs with finite checks.

~~~sh
python -B search/cycle_windows.py
~~~


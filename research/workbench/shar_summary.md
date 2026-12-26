## Two switches with a shared color

[The note](shared_color.pdf) and [LaTeX source](shared_color.tex) give two constructions. In the first the dimension is three, the square has dimension seven and a proposed eight-input product takes exactly `2L+1` simultaneous rounds of deletion to empty. The marginal has `256L+1360` rows, with exactly 1,360 lacking the private move. Even after deleting rows, appending one arbitrary input cannot give five moves everywhere while keeping dimension three.

The second construction gives every edge pair as many private colors as desired. All four-input projections with the private input peel. The four choices of two tags and one slot per switch give dimension four.

[The checker](search/shared_color.py) includes the 23-cell pattern, the dimension and move tests, and explicit deletion on the path. The extended tests also check the first pass on all 2,611,456 joint rows for the shortest path.

~~~sh
python search/shared_color.py
python search/shared_color.py --test
~~~



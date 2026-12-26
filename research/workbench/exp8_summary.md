## An explicit square on eight inputs

[The finite example](explicit_eight.pdf) and [LaTeX source](explicit_eight.tex) give a separate check of the eight-input result. The [data](search/eight.dat) specify a class with 13,239,408 rows. The [Python checker](search/explicit_eight.py) verifies the moves and three projection tests by translations. The [C++ checker](search/verify_eight.cpp) works with every copy and can test all 35 relevant four-input projections on the full marginal. Both also accept [a second example](search/eight_large.dat) with 51,322,544 rows. The product moves follow from verified conditions for all marginal rows, without expanding the full joint set.

~~~sh
cd search
python explicit_eight.py
c++ -O3 -std=c++20 verify_eight.cpp -o verify_eight
./verify_eight < eight.dat
./verify_eight --all < eight.dat
~~~



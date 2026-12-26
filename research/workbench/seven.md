## Seven disjoint positions with one arbitrary alphabet

The [ten-page proof](seven_disjoint.pdf) and [LaTeX source](seven_disjoint.tex) show that at most six positions can use only the symbols \((0,*),(1,*),(*,0),(*,1)\) up to relabeling. Even if the eighth position has arbitrarily many symbols, seven positions of this form are impossible. This excludes a construction that attempts to store every additional choice at a single exceptional input.

Deleting the eighth position leaves a set of possible labels above each sign pattern. Different sets on adjacent patterns force extra moves through stars. The [Python checker](search/seven_disjoint.py) verifies the four-bit inequality and a [positive integer combination](search/seven_disjoint_weights.json) of 97 counting inequalities. The second command removes symmetry reduction, testing 65,534 sets and 1,048,544 choices of forced directions. Both commands use only the standard library.

~~~sh
python search/seven_disjoint.py
python search/seven_disjoint.py --all-masks
~~~



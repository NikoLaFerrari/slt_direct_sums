## An alphabet-independent symmetry obstruction

The [seven-page proof](orbit_bound.pdf) and [LaTeX source](orbit_bound.tex) show that a finite row-transitive class of dimension at most three on at most eight inputs has at most four moves at every row. Symmetries may permute the inputs and apply separate bijections to their labels. In an eight-position product witness, each marginal row needs at least five moves. Thus at every row some input has moves only to rows in other symmetry orbits. This also excludes embedding such a marginal in a larger row-transitive class of dimension three on these inputs.

The first command checks the thirteen systems on [page 6](orbit_bound.pdf#page=6) with Python 3.10 or later. The other two commands reproduce the entire computation. The C++ program enumerates permutations of the inputs. The Python program checks all 150 surviving systems using label bijections, verifies their reductions to the thirteen examples, and confirms that none can give a table of dimension three. Both programs run on a single thread.

```sh
python search/orbit_labels.py
c++ -O3 -std=c++20 search/orbit_moves.cpp -o /tmp/orbit_moves
python search/orbit_labels.py /tmp/orbit_moves
```



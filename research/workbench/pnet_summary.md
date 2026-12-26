## Cycles at two private inputs

[Cycles at two private inputs](private_cycles.pdf) and [the source](private_cycles.tex) strengthen the earlier path argument. In any finite table of ordinary DS dimension at most a, for a at least three, with at least 2a−1 moves per row including p and q, every component of the bipartite graph on their labels has cycle rank at least four. Any number of parallel paths between two endpoints is impossible, whatever their lengths. This includes either marginal in the proposed eight-input construction with two private inputs on each side.

The key map records sums of binary cycles over words with prescribed values on at most a−2 other inputs. It is injective. This also gives a test for larger graphs by averaging over spanning trees and an obstruction to graphs that become forests on deleting one label. The graph test alone fails at the complete bipartite graph on three vertices per side. Existence at cycle rank four remains open in this note.

[The checker](search/private_cycles.py) tests the graph inequalities by exact rational arithmetic and checks the map by elimination on 116 examples.

~~~sh
python search/private_cycles.py
python search/private_cycles.py --test
~~~


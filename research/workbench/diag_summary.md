## A finite realization theorem

[Finite diagrams for DS products](transition_diagrams.pdf) and the [LaTeX source](transition_diagrams.tex) give an exact construction criterion using finitely many row types, slot permutations and partial maps on labels. The proof uses [Auinger, Bitterlich and Otto, Theorem 2.4 and Lemma 2.5](https://www2.mathematik.tu-darmstadt.de/~otto/papers/hrfinal25.pdf). A successful diagram yields a finite product witness without constructing the covering group. The theorem leaves the number of types and tokens unrestricted. At eight inputs neither side can record only which labels stay unchanged.

The [checker](search/transition_diagrams.py) recovers the five-input example from 64 types. It also checks the component algorithm against direct path searches on random partial diagrams.

```sh
python search/transition_diagrams.py --test
python search/transition_diagrams.py --example > /tmp/diagram.json
python search/transition_diagrams.py /tmp/diagram.json 3 3
```

For a proposed eight-input witness use `4 4`. A JSON diagram specifies positive counts `types`, `slots`, `sides` and an `edges` list. Each edge has the form `[from, to, permutation, maps]`. All indices start at zero. The entry `maps[h][i]` is the list of images of tokens 0,1,… on side h at source slot i. The mark is 0. Use -1 for an undefined image or omit trailing undefined images. Include just one orientation of each generator. The checker adds its inverse.


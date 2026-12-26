## Two private inputs and parallel paths

[Private inputs and parallel paths](private_paths.pdf) and [the source](private_paths.tex) give an alphabet-independent graph restriction. In a marginal of an eight-input witness, suppose two inputs always move. Draw the bipartite graph of their labels. Every component has cycle rank at least three. This rules out three internally disjoint paths with common endpoints at every length.

The main linear lemma applies whenever two classes of dimension at most r cover a table. Relations that annihilate all functions of at most 2r inputs have a basis with disjoint supports, each of size at least 2^(2r+1). The note also gives a 47-row dimension-two table with exactly three moves per row and two forest projections on pairs. Two such pairs are optimal on four inputs.

[The checker](search/private_paths.py) verifies the examples by direct deletion and exact linear algebra. The optional test includes 288 path projections.

~~~sh
python search/private_paths.py
python search/private_paths.py --test
~~~



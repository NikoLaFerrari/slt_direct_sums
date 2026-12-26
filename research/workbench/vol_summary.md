## A lower bound of 2,560 rows

The [factor-four proof](volume_four.pdf) and [LaTeX source](volume_four.tex) apply in arbitrary dimension and with arbitrary label alphabets. If the marginal DS dimensions sum to $s<d$, then $|W|\ge4\cdot2^d\,2^{d-s-1}$. On seven positions this gives at least 512 rows for two dimension-three classes. On eight positions the four-label theorem forces some joint alphabet of size $q\ge5$, so the bound is $512q\ge2{,}560$.

The proof tests even subsets inside the full product of the two marginal traces. It can therefore use rows absent from the chosen witness. Among 100,588 assignments on 9,577 projected triples, 4,516 assignments reach this step. The full check solves 13,632 binary linear systems and excludes all of them.

```sh
python search/parity_size.py
python search/parity_spectrum.py
c++ -O3 -std=c++20 search/volume_four.cpp -o /tmp/volume_four
python search/volume_four.py /tmp/volume_four --repeat
```

Omit `--repeat` to skip equivalent assignments in the last step. Both runs use the standard library only. The driver generates its own pair graphs and checks that the C++ enumeration reaches its final record. The [earlier bound](ds_product_witnesses.pdf#page=25) and `search/check_volume.py` remain available for comparison.



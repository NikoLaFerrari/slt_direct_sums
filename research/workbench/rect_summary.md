## When the two query inputs need to interact

[The proof](rectangular_compression.pdf) and [source](rectangular_compression.tex) show that on the r-th power of H, any decoder with uniformly bounded VC dimension across the query splits needs width at least B(H)^r. The argument converts such a decoder to one using separate lists at the inputs while keeping a shared message. Pages 6–7 give the resulting obstruction and the communication lower bound. Pages 8–14 characterize all simultaneous profiles of ordinary and rectangular compression. These are written proofs.

[The test](search/rectangular_compression.py) checks 4,096 binary grids, 624 votes in which every candidate has a miss, the excluded-pair identity, 4,096 repetition tests and 100 two-factor spectra.

~~~sh
python -B search/rectangular_compression.py
~~~


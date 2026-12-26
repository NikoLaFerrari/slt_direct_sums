## Compression with finite labels and total functions

[The finite-label paper](finite_label_compression.pdf) and [source](finite_label_compression.tex) fill all intermediate values of B(F ⊗ G) between max(al,kb) and ab for total classes with compression widths a,b and PAC widths k,l at least two. The examples use exactly a and b labels. See page 11 for prescribed local covers, β and simultaneous pair widths.

Pages 3–10 give the exact cost of a shared background label with replicated inputs and independent erasures. This yields a sharp minimum at all powers within that model. For general finite-label total squares we have the full interval when K ≥ 3. At B = 3 and K = 2, the constructions give 7, 8 and 9. The general lower bound is six.

The proof is written, using [the diagonal construction](compression_by_diagonals.pdf). [The checks](search/erasure_widths.py) include 27,900 direct erasure counts, 73,327 pair patterns and 90 conditional spectra.

~~~sh
python -B search/erasure_widths.py
~~~


from pathlib import Path
p=Path('update_tex.py');f=p.read_text()
f=f.replace('src=src.replace(marker,extras+marker)',r"""extras+=Path('aa.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)""")
p.write_text(f)
p=Path('update_md.py');f=p.read_text()
f=f.replace('- The five remaining shapes with a pure ternary',r'''- Without a cap on joint labels, a marginal with three nonbinary inputs still needs at least two with four or more marginal labels. The proof removes the private-label assumptions from the earlier ternary test. The 873 refutations handle the local exclusions and most extensions. Pairwise intersection and deletion leave only six triples of label sets to test directly, and all fail. [Proof, pp. 35–37](ds_product_witnesses.pdf#page=35) · [Enumeration](search/five_bit_axes.cpp) · [Formulas](search/five_bit_ternary.py) · [Manifest](search/five_bit_ternary_proofs.json) · [Proofs](search/five_bit_ternary_proofs.tar.xz)
- The five remaining shapes with a pure ternary''')
cmd='python search/five_bit_search.py /tmp/slt-planes.txt /path/to/drat-trim --two-quaternary'
f=f.replace(cmd,cmd+'''
c++ -O3 -std=c++20 search/five_bit_axes.cpp -o /tmp/slt-axes
/tmp/slt-axes
python search/five_bit_ternary.py /tmp/slt-planes.txt /path/to/drat-trim''')
p.write_text(f)

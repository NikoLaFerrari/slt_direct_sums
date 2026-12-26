from pathlib import Path
src=Path('update_tex.py')
s=src.read_text().replace('1,371 reduced profiles remain','1,276 reduced profiles remain').replace('src=src.replace(marker,extras+marker)',r"""extras+=Path('fivebits.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)""")
src.write_text(s)
src=Path('new_pages.tex')
s=src.read_text().replace(r'&154&544&673&1,371\\',r'''&154&544&673&1,371\\
Also page~\pageref{pg:fivebits}&448&3,119&4,370&7,937&154&519&603&1,276\\''')
src.write_text(s)
src=Path('project/search/normalize_profiles.py')
s=src.read_text().replace('small_marginal, four_bits=False):','small_marginal, four_bits=False, five_bits=False):').replace('    if s.startswith("PP"):', '''    if five_bits and n == 3 and s.count("Q") < 2:
        return False
    if s.startswith("PP"):''').replace('small_marginal, four_bits) for side','small_marginal, four_bits, five_bits) for side').replace('    if args.export:', '''    raw, reduced = verify(True, True, True, True)
    print("Three tags with two private ternary alphabets", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 448, 7: 3119, 8: 4370}
    assert count_by_size(reduced) == {6: 154, 7: 519, 8: 603}
    if args.export:''')
src.write_text(s)
src=Path('update_md.py')
s=src.read_text().replace('1,371','1,276').replace('1371.json','1276.json').replace('8,082','7,937').replace('| 154 | 544 | 673 |','| 154 | 544 | 673 |\n| Also exclude two ternary tags with private labels and five bits | 448 | 3,119 | 4,370 | 154 | 519 | 603 |').replace('- The five remaining shapes', '''- With five bits and three nonbinary tags, the dimension is at least four if two tags have three labels and require a move at two specified labels. The other tag has no alphabet cap. The enumeration gives 777 possible sets for the least expensive tag value. Of these, 774 are excluded locally. Two need six extension checks, and the last shape fails in every one of 2,421,824 candidate triples. [Proof, pp. 31–33](ds_product_witnesses.pdf#page=31) · [Enumeration](search/five_bit_planes.cpp) · [Formulas](search/five_bit_search.py) · [Manifest](search/five_bit_proofs.json) · [Proofs](search/five_bit_proofs.tar.xz)
- The five remaining shapes''').replace('python search/check_four_bits.py','''python search/check_four_bits.py
c++ -O3 -std=c++20 search/five_bit_planes.cpp -o /tmp/slt-planes
/tmp/slt-planes > /tmp/slt-planes.txt
python search/five_bit_search.py /tmp/slt-planes.txt /path/to/drat-trim''')
src.write_text(s)

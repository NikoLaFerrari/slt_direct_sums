from pathlib import Path
p=Path('update_tex.py')
s=p.read_text().replace("src=src.replace(marker,extras+marker)",r"""extras+=Path('current.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)""")
s=s.replace(r'The counts continue on pages~\pageref{pg:small} and \pageref{pg:mixedtwo}.',r'The counts continue on pages~\pageref{pg:small} and \pageref{pg:current}.')
p.write_text(s)
p=Path('update_md.py')
s=p.read_text().replace('**1,168**','**925**').replace('**140 reduced profiles**','**102 reduced profiles**').replace('count 5,947 in total','count 4,881 in total').replace('the 1,168 reduced ones','the 925 reduced ones').replace('1168.json','925.json')
s=s.replace('\n\n- When both ternary',r'''
| Also exclude seven disjoint doubled pairs with a binary square | 340 | 2,303 | 3,303 | 140 | 471 | 556 |
| Also exclude four nonbinary positions and three bits | 286 | 1,899 | 2,696 | 102 | 355 | 468 |

- Under the four-label cap, any factor with exactly four nonbinary positions must use all four remaining positions as bits. The three-bit result uses 1,902 unions of ordinary words. A direct grid check handles 3,781 of the 3,804 budgets and separate refutations handle the remaining 23. [Proof, pp. 54–56](ds_product_witnesses.pdf#page=54) · [Grid checker](search/mixed_three.cpp) · [Proof verifier](search/mixed_three.py)
- Seven disjoint doubled pairs together with one binary square are impossible. The proof bounds the size and number of moves in the intersection of the two bit slices. [Proof, pp. 51–53](ds_product_witnesses.pdf#page=51)
- When both ternary''')
s=s.replace('python search/check_disjoint.py', '''c++ -O3 -std=c++20 search/mixed_three.cpp -o /tmp/slt-mixed-three
/tmp/slt-mixed-three search/mixed_three_prices.txt > /tmp/slt-mixed-three.txt
python search/mixed_three.py /tmp/slt-mixed-three.txt /path/to/drat-trim
python search/check_disjoint.py''')
p.write_text(s)

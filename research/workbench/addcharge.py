from pathlib import Path
p=Path('charge.tex')
s=p.read_text().replace(r'By \wang{Theorem~7.1 and Appendix~E.2} and page~\pageref{pg:fourbits}, it suffices to rule out a finite trace of minimum activity five and DS dimension at most three on three nonbinary tags and five bits. We do this directly, independently of the SAT proofs on pages~\pageref{pg:fivebits}--\pageref{pg:AA3}.',r'''By \wang{Theorem~7.1} each marginal already needs three nonbinary positions. Each row has at least five moves by page~\pageref{pg:palette}. We now rule out any finite trace of minimum activity five and dimension at most three on three nonbinary tags and five bits, allowing constant bits. This argument is independent of the SAT proofs on pages~\pageref{pg:fivebits}--\pageref{pg:AA3}.''')
p.write_text(s)
p=Path('update_tex.py')
s=p.read_text().replace('Under this cap each marginal needs at least four nonbinary inputs. ','').replace('We prove that eight inputs require at least 1,792 rows,',r'We prove that eight inputs require at least four nonbinary positions in each factor, with no alphabet cap (page~\pageref{pg:charge}). They require at least 1,792 rows,')
if 'charge.tex' not in s:s=s.replace('src=src.replace(marker,extras+marker)',r"""extras+=Path('charge.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)""")
p.write_text(s)
p=Path('update_md.py')
s=p.read_text().replace('Both factors require at least four nonbinary inputs. ','').replace('An eight-input witness requires **at least 1,792 rows**.', 'An eight-input witness requires **at least four nonbinary positions in each factor**, with no cap on alphabet sizes, and **at least 1,792 rows**.')
extra='''- The unrestricted four-position theorem uses all three tags together. Counting shattered pairs and triples limits the sum of the three alphabet sizes to ten. A sharper inequality on three-by-three grids rules out both remaining size patterns, (3,3,3) and (3,3,4). The verification checks 9,062 unions and 51,180,414 possible layers by integer arithmetic. It is independent of the earlier SAT cases. [Proof, pp. 38–43](ds_product_witnesses.pdf#page=38) · [Checker](search/five_bit_charge.cpp) · [Prices](search/five_bit_prices.txt) · [Sharp local example](search/check_charge_example.py)
'''
if 'five_bit_charge.cpp' not in s:s=s.replace('- With exactly three nonbinary',extra+'- With exactly three nonbinary').replace('python search/check_four_bits.py','''c++ -O3 -std=c++20 -pthread search/five_bit_charge.cpp -o /tmp/slt-charge
/tmp/slt-charge search/five_bit_prices.txt 6
python search/check_charge_example.py
python search/check_four_bits.py''')
p.write_text(s)

from pathlib import Path
p=Path('update_tex.py')
s=p.read_text()
s=s.replace("src=src.replace(marker,extras+marker)",r"""extras+=Path('mixed.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)""")
s=s.replace('There are 1,271 reduced profiles left, including 154 with two ternary inputs.',r'After the mixed count on page~\pageref{pg:mixedtwo}, 1,169 reduced profiles remain, including 140 with two ternary inputs.')
s=s.replace(r'The updated count is on page~\pageref{pg:small}.',r'The counts continue on pages~\pageref{pg:small} and \pageref{pg:mixedtwo}.')
p.write_text(s)
p=Path('charge.tex')
s=p.read_text().replace('including every reduced profile on page~\\pageref{pg:QT}.','and by itself leaves all 1,271 profiles in the last row of the table on page~\\pageref{pg:small}.')
p.write_text(s)
p=Path('project/search/normalize_profiles.py')
s=p.read_text().replace('five_bits=False, three_tags=False):','five_bits=False, three_tags=False, mixed_two=False):')
s=s.replace('if s.startswith("PP"):', '''if mixed_two and n == 4 and s.count("B") == 2 and ("T" in s or "P" in s):
        return False
    if s.startswith("PP"):''')
s=s.replace('five_bits, three_tags) for side','five_bits, three_tags, mixed_two) for side')
s=s.replace('    if args.export:', '''    raw, reduced = verify(True, True, True, True, True, True)
    print("Four tags with a ternary label set and two bits", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 340, 7: 2303, 8: 3305}
    assert count_by_size(reduced) == {6: 140, 7: 471, 8: 558}
    if args.export:''')
p.write_text(s)
p=Path('update_md.py')
s=p.read_text().replace('**154 reduced profiles**','**140 reduced profiles**').replace('**1,271**','**1,169**').replace('count 7,907 in total','count 5,948 in total').replace('the 1,271 reduced ones','the 1,169 reduced ones').replace('1271.json','1169.json')
s=s.replace('\n\n- The unrestricted four-position',r'''
| Also exclude four nonbinary positions with one ternary and two bits | 340 | 2,303 | 3,305 | 140 | 471 | 558 |

- With four nonbinary positions and two bits, even a single ternary position is impossible. The other three alphabet sizes are arbitrary. A count using cycle spaces on pairs that include the ternary position reduces the proof to six local unions. Four follow from integer weights and two from a small grid search. [Proof, pp. 44–46](ds_product_witnesses.pdf#page=44) · [Standalone integer checker](search/mixed_two.cpp)
- The unrestricted four-position''')
s=s.replace('c++ -O3 -std=c++20 -pthread search/five_bit_charge.cpp','c++ -O3 -std=c++20 search/mixed_two.cpp -o /tmp/slt-mixed-two\n/tmp/slt-mixed-two\nc++ -O3 -std=c++20 -pthread search/five_bit_charge.cpp')
p.write_text(s)

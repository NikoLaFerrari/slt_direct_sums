from pathlib import Path
p=Path('update_tex.py')
s=p.read_text()
s=s.replace("src=src.replace(marker,extras+marker)",r"""extras+=Path('disjoint.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)""")
s=s.replace(r'After the mixed count on page~\pageref{pg:mixedtwo}, 1,169 reduced profiles remain, including 140 with two ternary inputs.',r'The counts on pages~\pageref{pg:mixedtwo} and \pageref{pg:disjointend} leave 1,168 reduced profiles, including 140 with two ternary inputs.')
p.write_text(s)
p=Path('project/search/normalize_profiles.py')
s=p.read_text().replace('three_tags=False, mixed_two=False):\n    remaining = set()','three_tags=False, mixed_two=False, disjoint=False):\n    remaining = set()')
s=s.replace('    for p in profiles(REDUCED):','''    for p in profiles(REDUCED):
        if disjoint and all(disjoint_pair(TABLES[i]) for i in p):
            continue''')
s=s.replace('def count_by_size(group):','''def disjoint_pair(table):
    a, b = table
    return (letter(a) == letter(b) == "T"
            and all(a.count(x) == 1 or b.count(y) == 1 for x, y in zip(a, b)))


def count_by_size(group):''')
s=s.replace('    if args.export:', '''    raw, reduced = verify(True, True, True, True, True, True, disjoint=True)
    print("Disjoint doubled pairs", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 340, 7: 2303, 8: 3304}
    assert count_by_size(reduced) == {6: 140, 7: 471, 8: 557}
    if args.export:''')
p.write_text(s)
p=Path('update_md.py')
s=p.read_text().replace('**1,169**','**1,168**').replace('count 5,948 in total','count 5,947 in total').replace('the 1,169 reduced ones','the 1,168 reduced ones').replace('1169.json','1168.json')
s=s.replace('\n\n- With four nonbinary positions',r'''
| Also exclude disjoint doubled pairs at every input | 340 | 2,303 | 3,304 | 140 | 471 | 557 |

- When both ternary projections double disjoint pairs at all eight inputs, rows with five moves force full binary cubes in the other factor. Counting how many rows these cubes need as neighbors contradicts a dimension bound. The closest case requires at least 336 incidences and allows at most 335. [Proof, pp. 47–50](ds_product_witnesses.pdf#page=47) · [Short integer check](search/check_disjoint.py)
- With four nonbinary positions''')
s=s.replace('c++ -O3 -std=c++20 search/mixed_two.cpp','python search/check_disjoint.py\nc++ -O3 -std=c++20 search/mixed_two.cpp')
p.write_text(s)

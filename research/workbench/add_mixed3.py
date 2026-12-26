from pathlib import Path
p=Path('update_tex.py')
s=p.read_text()
s=s.replace("src=src.replace(marker,extras+marker)",r"""extras+=Path('onebb.tex').read_text().rstrip()+'\n\n'
extras+=Path('mixedthree.tex').read_text().rstrip()+'\n\n'
src=src.replace(marker,extras+marker)""")
s=s.replace(r'The counts on pages~\pageref{pg:mixedtwo} and \pageref{pg:disjointend} leave 1,168 reduced profiles, including 140 with two ternary inputs.',r'Under that cap, four nonbinary positions in either factor force four binary positions there too. The counts on page~\pageref{pg:current} leave 925 reduced profiles, including 102 with two ternary inputs.')
p.write_text(s)
p=Path('project/search/normalize_profiles.py')
s=p.read_text()
s=s.replace('three_tags=False, mixed_two=False):','three_tags=False, mixed_two=False, mixed_three=False):')
s=s.replace('    if s.startswith("PP"):', '''    if mixed_three and n == 4 and s.count("B") == 3 and s.count("Q") <= 2:
        return False
    if s.startswith("PP"):''')
s=s.replace('mixed_two=False, disjoint=False):','mixed_two=False, disjoint=False, one_square=False, mixed_three=False):')
s=s.replace('        if all(passes_side', '''        if one_square and sum(disjoint_pair(TABLES[i]) for i in p) == 7 and any(KINDS[i] == ("B", "B") for i in p):
            continue
        if all(passes_side''')
s=s.replace('five_bits, three_tags, mixed_two) for side','five_bits, three_tags, mixed_two, mixed_three) for side')
s=s.replace('    if args.export:', '''    raw, reduced = verify(True, True, True, True, True, True, disjoint=True, one_square=True)
    print("Seven disjoint doubled pairs with one square", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 340, 7: 2303, 8: 3303}
    assert count_by_size(reduced) == {6: 140, 7: 471, 8: 556}
    raw, reduced = verify(True, True, True, True, True, True, disjoint=True, one_square=True, mixed_three=True)
    print("Four tags with three bits", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 286, 7: 1899, 8: 2696}
    assert count_by_size(reduced) == {6: 102, 7: 355, 8: 468}
    if args.export:''')
p.write_text(s)

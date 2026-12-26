from pathlib import Path
src=Path('project/search/normalize_profiles.py')
f=src.read_text().replace('four_bits=False, five_bits=False):','four_bits=False, five_bits=False, three_tags=False):')
f=f.replace('    if s.startswith("PP"):','    if three_tags and n == 3:\n        return False\n    if s.startswith("PP"):')
f=f.replace('four_bits, five_bits) for side','four_bits, five_bits, three_tags) for side')
f=f.replace('    if args.export:', '''    raw, reduced = verify(True, True, True, True, True)
    print("All three-tag shapes", len(raw), dict(sorted(count_by_size(raw).items())),
          "reduced", len(reduced), dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 448, 7: 3119, 8: 4340}
    assert count_by_size(reduced) == {6: 154, 7: 519, 8: 598}
    if args.export:''')
src.write_text(f)

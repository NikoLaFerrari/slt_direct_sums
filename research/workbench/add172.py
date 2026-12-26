from pathlib import Path
src=Path('project/search/two_tag_construction.py')
s=src.read_text()
i=s.index('HISTORY =')
s=s[:i]+'''# Every row of this third template has four or five moves.
FOUR_MOVES = {111: 45, 113: 45, 122: 245, 123: 445, 131: 63,
              132: 245, 212: 195, 231: 325, 232: 455, 311: 365,
              312: 216, 313: 438, 322: 245, 323: 438, 331: 360}

'''+s[i:]
i=s.index('def global_class')
s=s[:i]+'''def activity(rows):
    axes = range(len(next(iter(rows))))
    lines = [Counter(delete(w, j) for w in rows) for j in axes]
    return {w: sum(lines[j][delete(w, j)] > 1 for j in axes) for w in rows}


def minimum_moves(rows, need):
    """Largest subset in which every row has at least need moves."""
    rows = set(rows)
    while rows:
        new = {w for w, count in activity(rows).items() if count >= need}
        if new == rows:
            break
        rows = new
    return rows


def forced_rows(rows, need):
    """Rows present in every nonempty subset of the required minimum degree."""
    return {w for w in rows if not minimum_moves(rows - {w}, need)}


def check_extra_input():
    v = local(FOUR_MOVES)
    assert len(v) == 172
    assert Counter(activity(v).values()) == {4: 47, 5: 125}
    required = forced_rows(v, 4)
    assert len(required) == 75
    cube = set(product((0, 1), (0, 3), (0, 1)))
    for r in cube:
        tags = (1, 2) if r == (0, 3, 0) else (0, 1)
        assert tags + r in required
    assert peel(w[2:] for w in required)[0] == cube
    print("172 rows, 75 forced rows and all eight corners verified.")


'''+s[i:]
s=s.replace('    check_exchanges(v)','    check_extra_input()\n    check_exchanges(v)').replace('Both local examples','All three local examples')
src.write_text(s)

from pathlib import Path
p=Path("project/search/private_input.py")
s=p.read_text()
a=s.index("    if verbose:\n        print(n, ")
s=s[:a]+'''    needed = set()
    for w in rows:
        for i in required(w) - moves(w, counts, set()):
            possibilities = {sum(x << j for j, x in enumerate(t))
                             for t in product(range(2), repeat=3) if any(t)
                             if all(k == i or fixed((0,) + t, FIX[n][k][a])
                                    for k, a in enumerate(w))}
            assert len(possibilities) == 1
            needed.update(possibilities)
    assert needed == ({1, 2, 4} if n == 156 else {1, 2, 3, 4})
    assert all(not private_core(rows - {w}, free) for w in rows)
    # On a single-role projection every free tag move can use one of
    # these compulsory directions. A, B jointly identify the parameter.
    for r in (0, 1):
        keep = (r, 2, 3, 4)
        for v in project(rows, keep):
            for i in flags(n, keep, v):
                assert i in (1, 2)
                assert any([j for j, (k, a) in enumerate(zip(keep, v))
                            if not fixed((0,) + tuple(b >> t & 1 for t in range(3)),
                                         FIX[n][k][a])] == [i] for b in needed)
'''+s[a:]
s=s.replace('    return rows, free, residual','''    sizes = {156: (0, 73, 74, 0, 36, 77), 164: (0, 0, 75, 0, 0, 75)}
    assert tuple(map(len, residual.values())) == sizes[n]
    return rows, free, residual''')
s=s.replace('        print("explicit", n, group', '''        expected_widths = {
            156: [1+3*q**2, 1+2*q**2+q, 3*q**2, 3*q**2, q**2+q**3+q],
            164: [1+2*q**2+q, 2+2*q**2, 2*q**2+q**3, 3*q**2, 2*q**3+1],
        }
        assert widths == expected_widths[n]
        print("explicit", n, group''')
p.write_text(s)

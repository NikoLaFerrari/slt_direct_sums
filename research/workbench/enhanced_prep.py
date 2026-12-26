s=open("support_cases.py").read()
s=s.replace("    exceptional_lines = []", """    # heavy[w] can be witnessed by two independent cycles at w.
    large = {w: form.var() for w in words}
    for w in words:
        form.add(-large[w], selected[w])
    bound(form, list(selected.values()) + list(large.values()), cap)
    rich_at = {}
    exceptional_lines = []""")
s=s.replace("            # A central-only", """            form.add(-e, large[line[0]], large[line[1]])
            form.add(-e, -large[line[2]])
            form.add(-e, -large[line[0]], -large[line[1]])
            # A central-only""")
s=s.replace("                for key, members in cells.items():", """                excess = defaultdict(list)
                for w, v in large.items():
                    excess[tuple(w[i] for i in keep)].append(v)
                for key, members in cells.items():""")
s=s.replace("                    if key in heavy:", """                    second = form.var()
                    for x in excess[key]:
                        form.add(-x, second)
                    charges.append(second)
                    if key in heavy:""")
s=s.replace("                        charges.extend([rich] * 3)", """                        form.add(-rich, second)
                        charges.extend([rich] * 2)
                        if size==2:
                            rich_at[keep, key] = rich""")
s=s.replace("            moves(lookup)", """            if ((i, j), p) in rich_at:
                for v in lookup.values():
                    form.add(-v, -rich_at[(i,j), p])
            moves(lookup)""")
s=s.replace("from cut_caps import add_cut_caps","from enhanced_cuts import add_cut_caps").replace("neighbor, status)","neighbor, status, large)")
s=s.replace("from pure_projection import add_layers","from real_layers import add_layers").replace("sizes, kinds, neighbor, case)","sizes, kinds, neighbor, case, status, large)")
open("enhanced.py","w").write(s)
s=open('cut_caps.py').read().replace("status=None)","status=None, large=None)")
s=s.replace("                for src, dst in ((a, b), (b, a)):", """                dual = f.var()
                hits.append(dual)
                ordinary.append(dual)
                for src, dst in ((a, b), (b, a)):""")
s=s.replace("                    f.add(-mandatory, -selected[words[dst]], *alternatives, hit)", """                    f.add(-mandatory, -selected[words[dst]], *alternatives, hit)
                    if large:
                        f.add(-mandatory, -large[w], -selected[words[dst]], *alternatives, dual)
                        f.add(-mandatory, -large[w], -selected[words[dst]], *alternatives, large[words[dst]])""")
open("enhanced_cuts.py","w").write(s)
s=open("project/search/pure_projection.py").read().replace("neighbor, case)","neighbor, case, status, large)")
s=s.replace("    for i, j in combinations(axes, 2):", """    else:
        from pin_exception import patterns
        ctx = (0,) * case + (2,) * (t - 1 - case) + (0,) * (len(kinds) - t)
        for label, mask in enumerate(patterns()):
            for e, v in enumerate(rows[(label,) + ctx]):
                f.add(v if mask >> e & 1 else -v)
    for (j, c), (g, ex) in status.items():
        vs = [rows[c[:j]+(v,)+c[j:]] for v in range(3)]
        for col in zip(*vs):
            f.add(-ex, *col)
        for i,k in combinations(range(3), 2):
            for mask in EVEN[1:]:
                f.add(-ex,*(-vs[l][e] for l in (i,k) for e in range(9) if mask>>e&1))
    for w, vs in rows.items():
        for es in combinations(vs,7):
            f.add(*(-v for v in es),large[w])
        for a,b in combinations(range(3),2):
            for l in ([[vs[3*i+y] for i in [a,b] for y in range(3)], [vs[3*x+i] for i in [a,b] for x in range(3)]]):
                f.add(*(-v for v in l),large[w])
    for i, j in combinations(axes, 2):""")
open("real_layers.py","w").write(s)

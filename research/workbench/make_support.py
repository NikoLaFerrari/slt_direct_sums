from pathlib import Path
from textwrap import indent
folder=Path('project/search')
def before(name):return (Path("baseline")/name).read_text()
def wrap(text,a,b,condition):
 p=text.index(a);q=text.index(b,p)
 prefix=a[:len(a)-len(a.lstrip())]
 return text[:p]+prefix+"if "+condition+":\n"+indent(text[p:q],"    ")+text[q:]
s=Path("enhanced.py").read_text()
s=s.replace("residual_rank=False):","residual_rank=False, double_cycles=False):")
s=s.replace("    # heavy[w] can be witnessed by two independent cycles at w.","""    # In a genuine filling, large[w] means that the graph at w has
    # cycle dimension at least two. The implications below only recognize
    # some ways of forcing it, which suffices for a necessary test.
    large = {}""")
s=wrap(s,"    large = {w:","    rich_at =","double_cycles")
s=wrap(s,"            form.add(-e, large", "            # A central", "double_cycles")
s=wrap(s,"                    second = form.var()", "                    if key in heavy:", "double_cycles")
s=wrap(s,"                        form.add(-rich, second)", "                bound(form, charges", "double_cycles")
s=s.replace("                bound(form, charges", """                        else:
                            charges.extend([rich] * 3)
                bound(form, charges""")
s=s.replace("            if ((i, j), p) in rich_at:", """            # A rich cell already contains every pure edge. It cannot
            # serve as the omitted pair that breaks a projected cycle.
            if ((i, j), p) in rich_at:""")
s=s.replace('size==2','size == 2').replace('rich_at[(i,j), p]','rich_at[(i, j), p]')
s=s.replace('from enhanced_cuts import','from cut_caps import').replace('from real_layers import','from pure_projection import')
s=s.replace("    if case is not None and (not cut_caps", """    if double_cycles and (case is None or not project_cost):
        raise ValueError("the double-cycle option needs a case, projected costs and cut caps")
    if case is not None and (not cut_caps""")
s+="\n"+before("residual_relaxation.py")[before("residual_relaxation.py").index("if __name__"):]
s=s.replace("choices=range(-1, 5)","choices=range(-1, 6)").replace("    if args.exception_case is not None and (args.shape != 'TTTTT' or not args.cut_caps):","    if args.exception_case is not None and not args.cut_caps:").replace("requires TTTTT and --cut-caps","requires --cut-caps")
s=s.replace("    args = parser.parse_args()", """    parser.add_argument('--double-cycles', action='store_true',
                        help='propagate the cost of a second cycle and all nine-edge projected cells')
    args = parser.parse_args()""").replace("args.exception_case, args.residual_rank))","args.exception_case, args.residual_rank, args.double_cycles))")
(folder/'residual_relaxation.py').write_text(s)
s=Path('enhanced_cuts.py').read_text()
s=wrap(s,"                dual = f.var()", "                for src, dst", "large")
s=s.replace("                if large:\n                    dual", """                # With only two occupied levels a forced copy of a
                # two-cycle space consumes one additional dimension.
                if large:
                    dual""")
(folder/'cut_caps.py').write_text(s)
s=Path('real_layers.py').read_text().replace('case, status, large):','case, status=None, large=None):')
s=s.replace("    else:\n        from pin_exception import patterns","    elif large:\n        from ternary_lines import representative").replace("enumerate(patterns())","enumerate(representative())")
s=wrap(s,"    for (j, c), (g, ex) in status.items():","    for i, j in combinations(axes, 2):","large")
s=s.replace("        for (j, c), (g, ex) in status.items():","""        # Exceptional triples cover K_{3,3} and share no cycle between
        # two levels. Seven edges or a K_{2,3} force two dimensions.
        for (j, c), (_, ex) in status.items():""")
s=s.replace("vs = [rows[c[:j]+(v,)+c[j:]] for v in range(3)]","vs = [rows[c[:j] + (v,) + c[j:]] for v in range(3)]").replace("for i,k in","for i, k in").replace("f.add(-ex,*(-vs[l][e] for l in (i,k) for e in range(9) if mask>>e&1))","f.add(-ex, *(-vs[level][e] for level in (i, k) for e in range(9) if mask >> e & 1))")
s=s.replace("for es in combinations(vs,7):","for es in combinations(vs, 7):").replace("for v in es),large","for v in es), large").replace("for a,b in combinations(range(3),2):","for a, b in combinations(range(3), 2):")
s=s.replace("                for l in ([[vs[3*i+y] for i in [a,b] for y in range(3)], [vs[3*x+i] for i in [a,b] for x in range(3)]]):\n                    f.add(*(-v for v in l),large[w])","""                for edges in ([vs[3*i+y] for i in (a, b) for y in range(3)],
                              [vs[3*x+i] for i in (a, b) for x in range(3)]):
                    f.add(*(-v for v in edges), large[w])""")
(folder/'pure_projection.py').write_text(s)
s=before("ternary_lines.py").replace('from itertools import product','from itertools import product, permutations')
s=s[:s.index('if __name__')]+'''def representative():
    """The 72 exceptional lines form one orbit, including private swaps."""
    patterns = set()
    for a, b, c in product(SPACES, repeat=3):
        if (a ^ b) & ~c:
            continue
        if not any((x or y) and not (x ^ y) & ~c for x, y in product(SPACES[a], SPACES[b])):
            patterns.add((a, b, c))
    ref = min(patterns)
    orbit = set()
    for p, q, flip in product(permutations(range(3)), permutations(range(3)), (False, True)):
        move = [3*q[y] + p[x] if flip else 3*p[x] + q[y] for x, y in product(range(3), repeat=2)]
        a, b, c = (sum(1 << move[i] for i in range(9) if m >> i & 1) for m in ref)
        orbit.update(((a, b, c), (b, a, c)))
    assert orbit == patterns and len(orbit) == 72
    return ref


'''+s[s.index('if __name__'):]+'    print("Exceptional orbit representative:", representative())\n'
(folder/'ternary_lines.py').write_text(s)
s=before('replay_support_proofs.py')
s=s.replace('    parser.add_argument("--six-inputs",','    options = parser.add_mutually_exclusive_group()\n    options.add_argument("--six-inputs",')
s=s.replace('    args = parser.parse_args()', '''    options.add_argument("--ternary-pair", action="store_true", help="replay all 25 final two-ternary cases")
    args = parser.parse_args()''')
s=s.replace('    replay(str(args.checker.resolve()),','    if args.ternary_pair:\n        stem = "ternary_pair_proofs"\n    replay(str(args.checker.resolve()),')
(folder/'replay_support_proofs.py').write_text(s)

from aa_separator import *
def phi(form,rows,union,shattered,force):
 signals=[]
 for pair in GROUPS[2]:
    g=[shattered((0,1),h,pair) for h in product(range(3),repeat=2)]
    for threshold in (3,4):
        v=form.var();signals.append(v)
        bound(form,g+[-v]*(10-threshold),9)
 bound(form,signals,force)
if __name__=='__main__':
 import aa_separator as a
 a.need=lambda *args:phi(*args[:-1],args[-1][1])
 args=[]
 for m in set(m for m,i in testlist()):
    args.append((m,int(sys.argv[2]),0,int(sys.argv[3])))
 args.sort(key=lambda t:(t[0] in (16383,16381,1013631),tt(t[0]).bit_count(),t[0]))
 with get_context('fork').Pool(int(sys.argv[1])) as pool:
    for x in pool.imap_unordered(find,args):print(*x,flush=True)

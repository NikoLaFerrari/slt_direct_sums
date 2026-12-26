from pathlib import Path
src=Path('mixstrength.py').read_text()
a=src.index('    return M\n\ndef solve_more')
src=src[:a]+'''        # Exact complementary moves for both bit levels.  If occupied
        # and deficient, a level is a pseudocube contained in the other.
        if p:
            for r in range(m+1):
                both=[];some=[];union=[]
                for desc,v in sets[1].items():
                    if sum(a>=3 for a,_,_,_ in desc)!=r:continue
                    dl=any(a==0 for a,_,_,_ in desc)
                    dr=any(b==0 for a,u,b,c in desc)
                    if dl and dr:both.append((v,.5))
                    if dl or dr:some.append((v,.5))
                p1=[];p2=[]
                for v,(a,b) in x[p,0,r,'V']:
                    if not a or not b:continue
                    if a==b and not border(p,a):p2.append((v,1))
                    if ((not (a&~b)) and not border(p,a)) or ((not (b&~a)) and not border(p,b)):p1.append((v,1))
                M.cons(both+scale(p2,-1));M.cons(some+scale(p1,-1))
        for desc_type in ('V','U'):
            for r in range(m+1):
                dy=[(v,1) for v,desc,bit in hist[p,desc_type] if (0 in desc or bit==0) and sum(a>=3 for a in desc)==r]
                if p:
                    M.cons(dy+[(v,-1) for v,h in x[p,0,r,'F' if desc_type=='V' else 'U'] if h and not border(p,h)])
                if desc_type=='U' and p<3:
                    M.cons(dy+[(v,-1) for v,(a,b) in x[p,0,r,'V'] if a==b and a and not border(p,a)])
    # For rank-sized distinguished sets: components over any fixed labels
    # are independent in their projected union, including after any projection.
    for s,e in ((3,'F'),(3,'U'),(2,'V')):
      for p in range(6-s):
        f=5-s-p
        for t in range(1,f+1):
            for r in range(f-t+1):
                need=[]
                for z in range(t+1):
                    prob=comb(r+z,r)*comb(f-r-z,t-z)/comb(f,t)
                    need.extend((v,db[s,h][3]*prob) for v,h in x[s,p,r+z,e])
                M.cons(need+[(v,-db[s,h][3]) for v,h in x[s,p+t,r,e]])
    for p in range(3):
        for r in range(3-p):
            M.cons([(v,db[3,h][3]) for v,h in x[3,p,r,'F']]+[(v,-db[3,h][3]) for v,h in x[3,p,r,'U']])
    return M

def solve_more''' +src[a+len('    return M\n\ndef solve_more'):]
src=src.replace('    if res.success:\n        for p in range(6):','    if res.success:\n        from mixdetails import detail\n        pickle.dump((N,bs,Z,x,hist,res),open("moredump-"+str(lo)+"-"+str(a)+".pickle","wb"))\n        detail(M,N,total,bs,Z,x,hist,res)\n        for p in range(6):')
Path('mixstrong2.py').write_text(src)

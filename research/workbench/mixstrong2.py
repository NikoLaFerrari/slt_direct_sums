from mixlp import *
def signed_rank(vals):
    mat={}
    for v in vals:
        while v:
            h=v.bit_length()
            if h in mat:v^=mat[h]
            else:mat[h]=v;break
    return len(mat)

@lru_cache(None)
def deficiency2(s,h):
    if isinstance(h,tuple):
        vals=[(x,z) for z,v in enumerate(h) for x in bits(v)]
    else:vals=[(x,0) for x in bits(h)]
    return len(vals)-signed_rank([sum(1<<(3*i+label(x,i)) for i in range(s))+(1<<(3*s+z)) for x,z in vals])

@lru_cache(None)
def mixed_runs(s,u):
    counts=Counter()
    for a,b in (u,u[::-1]):
      for x in bits(a):
        bit=bool(b>>x&1)
        desc=[]
        for i in range(s):
            label0=label(x,i)
            def mark(h):
                if not h>>x&1:return -1
                line=sum(((h>>(x+(k-label0)*3**i))&1)<<k for k in range(3))
                if label0==2:return line.bit_count()-1
                return 5 if line==7 else 4 if line==3 else 3 if line.bit_count()==2 else 6
            desc.append((mark(a),mark(a|b),mark(b),mark(a&b)))
        counts[bit,tuple(sorted(desc))]+=1
    return counts

def extra(M,N,total,bs,Z,x,hist,show=False,full=True,boxes=False):
    _,db,_=make_classes()
    for p in range(0,6):
        m=5-p
        if p>0:
            # Standard monomials surviving in C survive in projections
            # that contain their input sets because C commutes with projection.
            for e in ('C','F'):
                for j in range(1,len(bs[p,e])):
                    M.cons([(bs[p-1,e][j],comb(m,j)),(bs[p,e][j],-comb(m+1,j))])
        if m>=3:
            for e in ('F','U'):
                row=[(v,deficiency2(3,h)*comb(m,3)) for r in range(m-2) for v,h in x[3,p,r,e]]
                for targ in (['F','B'] if e=='F' else [e]):
                    col=row.copy()
                    for side in ['U','C'] if targ=='B' else [targ]:
                        for d,b in enumerate(bs[p,side]):
                            col.append((b,-comb(d,2)*(m-d)-comb(d,3)))
                    M.cons(col)
        if m>=2:
            row=[(v,deficiency2(2,h)*comb(m,2)) for r in range(m-1) for v,h in x[2,p,r,'V']]
            for d,b in enumerate(bs[p,'U']):row.append((b,-comb(d,2)))
            for d,b in enumerate(bs[p,'C']):row.append((b,-comb(m,2)+comb(m-d,2)))
            M.cons(row)
            # Counts of binary rectangles in C and motions in pair intersections.
            for s in (1,2):
                k=comb(m,s)
                obs=[]
                for r in range(m-s+1):
                    for v,(a,b) in x[s,p,r,'V']:
                        h=a&b
                        if s==1:
                            obs.append((v,-(m-1)*0-m*comb(h.bit_count(),2)))
                        else:
                            cost=0
                            for parts in planes(2,h):
                                for u,w in combinations(parts[:3],2):
                                    cost+=max(0,(u&w).bit_count()-1)
                            obs.append((v,k*cost))
                if s==1:inter=obs
                else:M.cons(inter+obs)
        if m<3 or not full: continue
        eq=defaultdict(list);frame=defaultdict(list)
        for e in ('V','U'):
            for v,desc,bit in hist[p,e]:frame[e,desc,bit].append((v,-1))
        kinds=[set(),set()]
        for r in range(m-1):
            for v,h in x[2,p,r,'V']:
                for (u,z),w in mixed_runs(2,h).items():
                    kinds[u].update(z)
                    eq[r,u,z].append((v,-w*comb(m,2)))
        sets=defaultdict(dict)
        for u in (0,1):
            for desc in combinations_with_replacement(sorted(kinds[u]),m):
                F,U,D,C=[tuple(sorted(z[i] for z in desc)) for i in range(4)]
                if F.count(0)>1 or U.count(0)>1 or D.count(0)>1:continue
                if not u and 0 in F:continue
                if p>=3 and (not u and any(a in (1,3,4) for a in F)):continue
                if p>=3 and (0 in D or 0 in F):continue
                if p>=2 and 0 in U and any(a in (1,3,4) for a in U):continue
                if p>=2 and 0 in U and U.count(0)>1:continue
                v=M.var()
                sets[u][desc]=v
                w=sum(c>=3 for c in F)
                frame['V',F,u].append((v,1))
                frame['U',U,-1].append((v,0.5 if u else 1))
                for sig,z in Counter(combinations(desc,2)).items():
                    r=w-sum(c[0]>=3 for c in sig)
                    eq[r,u,sig].append((v,z))
        for desc,v in sets[1].items():
            mirror=tuple(sorted((b,f,a,c) for a,f,b,c in desc))
            if mirror<desc:M.eq([(v,1),(sets[1][mirror],-1)])
        for row in eq.values():M.eq(row)
        for row in frame.values():M.eq(row)
        if show:print('paired',p,[len(t) for t in kinds],[len(sets[u]) for u in [0,1]])
        # Total number of boundary contexts between bit levels after
        # deleting p T directions that force common p-dimensional witnesses.
        if p==2:
            M.cons([(v,.5) for desc,v in sets[1].items() if any(a==0 or b==0 for a,f,b,c in desc)],4)
        if p==1:
            M.cons([(v,.5) for desc,v in sets[1].items() if any(a==0 or b==0 for a,f,b,c in desc)],18)
        # Exact complementary moves for both bit levels.  If occupied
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

def solve_more(lo=0,hi=40,a=0,b=10,obj='feas',**kwargs):
    M,N,total,bs,Z,x,hist=trial(b2min=lo,b2max=hi,b1min=a,b1max=b)
    extra(M,N,total,bs,Z,x,hist,True,**kwargs)
    res=M.solve({'feas':[],'min':total(0,'F'),'max':scale(total(0,'F'),-1),'min-b':[(bs[0,'U'][2],1)],'min-c':[(bs[0,'C'][1],1)]}[obj])
    if res.success:
        from mixdetails import detail
        pickle.dump((N,bs,Z,x,hist,res),open("moredump-"+str(lo)+"-"+str(a)+".pickle","wb"))
        detail(M,N,total,bs,Z,x,hist,res)
        for p in range(6):
            def value(t):return round(sum(float(res.x[v])*k for v,k in t),3)
            print(p,[(s,value(total(p,s)),[round(float(res.x[v]),2) for v in bs.get((p,s),[])]) for s in ['F','U','C']])
            if p<=2:
                for t in ['V','U']:
                    print(t,'defects',round(sum(res.x[v] for v,k,b in hist[p,t] if 0 in k or b==0),2),'alternatives',round(sum(res.x[v] for v,k,b in hist[p,t] if 5 in k or 2 in k),2))
    return res
if __name__=='__main__':
    args=list(map(int,sys.argv[1:5]));solve_more(*args,obj=sys.argv[5] if len(sys.argv)>5 else 'feas')

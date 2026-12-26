from tag4sat import *
def local_formula(path,m,kinds,cap):
 def extra(f,row,union,full,mix,letters,level):
    for a in range(3):
        for v in range(8):
            x=union((0,),(a,),v);f.add(x if m>>(a*8+v)&1 else -x)
    def lex(fn):lex_max(f,((v,row[fn(h),w]) for (h,w),v in row.items()),100)
    for i,k in enumerate(kinds):
        if not i:continue
        for a,b in combinations(range({'U':4,'Q':4,'T':2,'A':3}[k]),2):
            lex(lambda h:h[:i]+(a if h[i]==b else b if h[i]==a else h[i],)+h[i+1:])
    if kinds[1]==kinds[2]:lex(lambda h:(h[0],h[2],h[1]))
 return build(path,b=3,kinds=kinds,mc=cap,sym=False,extra=extra)

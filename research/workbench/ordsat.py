from run4s import *
from pathlib import Path
params={int(l.split()[0]):list(map(int,l.split()))[1:] for l in open('ord3.txt')}
def test(m):
 b,t,j,n,d=params[m]
 cap=3*j-6*b-2*t
 kinds=sys.argv[4]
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
 go(dict(key=f'ord-{kinds}-{m}',b=3,kinds=kinds,mc=cap,sym=False,extra=extra))
if __name__=='__main__':
 tests=[int(l.split()[0]) for l in open('ordsmall2.log') if 'NONE' not in l]
 with ThreadPoolExecutor(int(sys.argv[2])) as pool:list(pool.map(test,tests))

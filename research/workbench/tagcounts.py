import sys
sys.path.insert(0,'project/search')
import normalize_profiles as p
old=p.passes_side
for bad in (2,3,4):
 def new(s,*args):
    n=8-s.count('C')-s.count('B')
    return old(s,*args) and not(n==4 and s.count('B')<=bad)
 p.passes_side=new
 raw,filtered=p.verify(True,True,True,True,True)
 print('Up to',bad,len(raw),dict(sorted(p.count_by_size(raw).items())),len(filtered),dict(sorted(p.count_by_size(filtered).items())),flush=True)

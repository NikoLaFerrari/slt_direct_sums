from star_aa import *
from satinspect import tt
if __name__=='__main__':
 args=[]
 for m in set(m for m,i in testlist()):
   args.append(('AA',m,tuple(bits(profile(m))),int(sys.argv[2]),int(sys.argv[3])))
 args.sort(key=lambda x:(x[1] in (16383,1013631,16381),x[1]))
 with get_context('fork').Pool(int(sys.argv[1])) as pool:
    for x in pool.imap_unordered(test,args):print(*x,flush=True)

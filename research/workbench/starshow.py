from star_aa import *
from satinspect import tt
D=findstars('smallpair.log','star_aa.log')
for m in sorted(set(m for m,i in testlist()),key=lambda x:(tt(x).bit_count(),x)):
 tests=[','.join(map(str,GROUPS[2][q])) for q in sorted(D[m])]
 counts=[sum(i in GROUPS[2][q] for q in D[m]) for i in range(5)]
 print(tt(m).bit_count(),m,len(D[m]),''.join(map(str,sorted(counts,reverse=True))), ' '.join(x.replace(',','') for x in tests))

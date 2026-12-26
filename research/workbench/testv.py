from run4s import *
tests=[]
for b in (2,3,4):
 for kind in ('TTT','AAA','PTT'):
    for idx,(u,cap,t) in enumerate({2:[(15,9,0)],3:[(None,27,0),(255,9,1)],4:[(None,45,0),(None,40,1),(None,36,2)]}[b]):
        tests.append(dict(key=f'v{b}{kind}-{idx}',b=b,kinds=kind,u=u,tcap=t,vmax=cap))
with ThreadPoolExecutor(int(sys.argv[2])) as pool:list(pool.map(go,tests))

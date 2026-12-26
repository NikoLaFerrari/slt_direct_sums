from ex7 import *
def show(mode='gfwzb',cfg=(4,4,2,2),func=full):
 lp,q,v=func(7,0,0,0,mode,*cfg)
 z=lp.solve(sum(o['N'](k) for k in range(8) for o in (q,v)))
 if z.status:print('no',z.status);return
 for a in ((q,) if not cfg or cfg[0]==cfg[1] and cfg[2]==cfg[3] else (q,v)):
    names='m N p D A U up UU I ip J C'.split()
    print(' '.join(t.rjust(5) for t in names))
    for k in range(8):print(' '.join(f'{a[t](k)(z.x):5.1f}' for t in names))
    print('M',a['M'](4)(z.x),a['M'](5)(z.x),'sum',sum(a['N'](k)(z.x) for k in range(8)))
if __name__=='__main__':show()

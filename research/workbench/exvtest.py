from exv3 import *
def xt(fn,opts=True):
 def ff(*args):
    lp,r,s=fn(*args)
    r['local3']=local3(r,s,args[4]); s['local3']=local3(s,r,args[4])
    if opts:
        r['local5']=local5(r,args[4]);s['local5']=local5(s,args[4])
    return lp,r,s
 return ff
if __name__=='__main__':
 from exshow import show
 for fn in [full6,full7,full8]:
    for opt in [False,True]:
        print(fn,opt,flush=True)
        for cfg in [(),(3,3,3,3),(0,0,2,2)]:
            lp,r,s=xt(fn,opt)(7,0,0,0,'fwzbhda',*cfg)
            res=lp.solve(sum(o['N'](k) for k in range(8) for o in (r,s)))
            print(cfg,res.status,res.fun,flush=True)
        if opt and fn==full6:show('fwzbhda',(),xt(fn,opt))
        if fn==full6:
           for fnout in ('qgenout2.txt','qgenout3.txt','qgenout4.txt'):
            import exgen2
            orig=prep
            exgen2.prep=lambda:orig(fnout)
            z,c,lp,r,s=optimize('fwzbhda',(),xt(fn,opt))
            print(fnout,z,len(c),flush=True)

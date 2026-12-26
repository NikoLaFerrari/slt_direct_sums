from gen_sign import *
import four_label_bound as four
def bare(t):
 b=8-t
 r=[]
 for tag,z in four.system(four.name(t,b,0,0)):
    if tag in ('eligible rows','inactive stars','necessarily critical','impossible degree'):continue
    if tag in ('inclusions of marks','opposite faces','marked terms','marked supports','critical rows at marked supports'):continue
    r.append((tag,z))
 lp=prep(r)
 for k in range(t+1):
    lp.le(lp.x("C",k),lp.x("N",k),'critical')
    if k>5:lp.le(lp.x("C",k),0,'too many')
    lp.le(lp.x("U",k),(t-k)*lp.x("N",k),'allows')
    lp.le(2*lp.x("I",k),k*lp.x("N",k),'sign')
    lp.le(lp.x("h",k,0,0,0),math.comb(t,k),'support counts')
    if k>0:
        lp.le(lp.x("U",k-1),k*lp.x("N",k),'in out')
        lp.le(lp.x("U",k-1),k*lp.x("N",k)-lp.x("I",k),'in and out')
    lp.le(lp.x("U",k),(t-k)*lp.x("N",k)-(t-5)*lp.x("C",k),"critical cap")
 if b==0:lp.eq(lp.x("g",0,1,0,0)+lp.x("g",0,0,1,0),2*t,"connected degree")
 return lp
def printsol(lp,r):
 if not r.success:
    print("none")
    return
 for k in ['N','I','U','C','g','h']:
    print(k,{str(x[1:]):round(r.x[i],2)for i,x in enumerate(lp.V)if x[0]==k and abs(r.x[i])>1e-5})
if __name__=='__main__':
 for t in range(8,3,-1):
    lp=bare(t)
    print(t)
    printsol(lp,lp.solve(sum(lp.x("N",k)for k in range(t+1))))


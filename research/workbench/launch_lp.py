from concurrent.futures import ThreadPoolExecutor
import subprocess,os
def trial(v):
 d,l,h,o=v
 out='lp6b-'+str(d)+'-'+str(l)+'-'+str(h)+'-'+o
 with open(out+'.log','w') as stream:
    rv=subprocess.run(['python','-u','lp6_strength.py',str(d),str(l),str(h),o],stdout=stream,env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1','SLT_METHOD':'highs-ipm'})
 print(out,rv.returncode,open(out+'.log').readlines()[5:7],flush=True)
items=[(2,0,60,'min-b'),(2,0,60,'max'),(3,0,44,'feas'),(3,45,54,'feas'),(3,55,60,'feas'),(3,0,60,'max-b')]
with ThreadPoolExecutor(4) as pool:list(pool.map(trial,items))

from sat_jobs import run
from support_cases import encode
from concurrent.futures import ProcessPoolExecutor
from itertools import product
import sys, multiprocessing
def job(x):
 k,case,secs=x
 stem=f'dense-{k}-{case}'
 stats=encode(k,stem+'.cnf',True,False,True,case,False)
 print(stem,stats,flush=True)
 return run(stem,secs)
if __name__=='__main__':
 tasks=[(k,case,int(sys.argv[1])) for k in sys.argv[2:] for case in range(-1,k.count('T'))]
 with ProcessPoolExecutor(7,mp_context=multiprocessing.get_context("fork")) as pool:list(pool.map(job,tasks))

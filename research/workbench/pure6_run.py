from multiprocessing import get_context
from concurrent.futures import ProcessPoolExecutor
from sat_jobs import run
from pure6 import encode
import sys
def go(task):
    s,m,sec=task
    stem=f'pure6-{s}-{m}'
    stats=encode(s,stem+'.cnf',m,caps=2,force=True,trace_cost=True)
    print(stem,stats,flush=True)
    return run(stem,sec,True)
if __name__=='__main__':
    items=[(s,m,int(sys.argv[1])) for s in sys.argv[2:] for m in range(4)]
    with ProcessPoolExecutor(8,mp_context=get_context('fork')) as p: print(list(p.map(go,items)))

from sat_jobs import run
from support_cases import encode
from multiprocessing import get_context
from concurrent.futures import ProcessPoolExecutor
def trial(x):
    k,case,proof,rank,budget=x
    stem=f'fill-{k}-{case}-{int(rank)}'
    stats=encode(k,stem+'.cnf',True,True,True,case,rank)
    print(stem,stats,flush=True)
    return run(stem,budget,proof)
if __name__=='__main__':
    args=[('TTTTBB',1,True,False,200)]+[('TTTTTB',i,True,False,200) for i in (1,2)]+[('TTTTTT',i,True,False,200) for i in (0,1,2)]
    with ProcessPoolExecutor(6,mp_context=get_context('fork')) as pool:list(pool.map(trial,args))

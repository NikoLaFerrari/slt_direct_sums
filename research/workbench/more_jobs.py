from sat_jobs import run
from enhanced import encode
from multiprocessing import get_context
from concurrent.futures import ProcessPoolExecutor
def trial(x):
    k,case,proof,rank,budget,layers=x
    stem=f'enh-{k}-{case}-{int(rank)}{int(layers)}'
    stats=encode(k,stem+'.cnf',True,layers,True,case,rank)
    print(stem,stats,flush=True)
    return run(stem,budget,proof)
if __name__=='__main__':
    args=[]
    for layers in (False,True):
        args+=[(k,i,not layers,False,500,layers) for k,i in [('TTTTBB',1),('TTTTTB',1),('TTTTTB',2),('TTTTTT',1),('TTTTTT',2), ('TTTTTT',0)]]
    with ProcessPoolExecutor(10,mp_context=get_context('fork')) as pool:list(pool.map(trial,args))

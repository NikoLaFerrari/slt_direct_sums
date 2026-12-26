from packtt import *
from qtport2 import tasklist,costs
if __name__=='__main__':
    direct=[1012575,2061151,2079295,18852795,28036527,996159,2045759]
    args=[]
    for t,m in tasklist():
        q=4 if m in direct else 0
        stem=f'QTz-{q}-{m}' if t else f'QTsp-0-{m}'
        args.append((dict(q=q,mask=m,branch='QT',triples=costs[m],cap=35 if t and not q else None),Path('tt-proof')/stem,stem))
    package(args,Path('project/search/five_bit_quaternary_proofs'))

from aacases import *
from packtt import package
if __name__=='__main__':
    args=[]
    for rec in all_tasks(Path('verified-planes.txt')):
        here,stem=paths(rec)
        args.append((rec,here,stem))
    package(args,Path('project/search/five_bit_ternary_proofs'))

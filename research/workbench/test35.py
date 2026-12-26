from smallpair import *
if __name__=='__main__':
    args=[]
    for u,d in load('QT'):
        args.append(('QT',u,tuple(bits(profile(u))),35,180))
    args.sort(key=lambda t:(t[1] not in [20949935,26196923,28036591],-profile(t[1]).bit_count()))
    with get_context('fork').Pool(7) as pool:
        for x in pool.imap_unordered(test,args):print(*x,flush=True)

from smallpair import *
if __name__=='__main__':
    args=[]
    for u in [20949935,26196923,28036591]:
        for j in bits(profile(u)):
            args.append(('QT',u,(j,),3,100))
    with get_context('fork').Pool(5) as pool:
        for x in pool.imap_unordered(test,args):print(*x,flush=True)

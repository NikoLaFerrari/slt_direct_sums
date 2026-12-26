from ttport import *
if __name__=='__main__':
    args=[]
    kinds=sys.argv[1]
    n=int(sys.argv[2])
    opts=sys.argv[3]
    sec=int(sys.argv[4])
    low,top=map(int,sys.argv[5:7])
    for ln in open('verified-planes.txt'):
        t,m=map(int,ln.split())
        if low<=t<=top:args.append((0,m,kinds,sec,False,opts))
    run(args,n)

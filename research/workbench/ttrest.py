from ttport import *
if __name__=='__main__':
    args=[]
    complete={int(l.split()[1]):float(l.split()[3]) for f in ['satlocTT.log','satlocTT2.log'] for l in open(f) if l.split()[2]=='20'}
    for q,m in tasks(Path('verified-planes.txt')):
        if q or m in (1013631,16381):continue
        args.append((q,m,'TT',240,True,'sp'))
    args.sort(key=lambda t:-complete[t[1]])
    run(args,int(sys.argv[1]))

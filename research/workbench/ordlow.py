from run4s import *
def job(d):
 k,cap=d
 go(dict(key='ordlow-'+k+'-'+str(cap),b=3,kinds=k,mc=cap,sym=True))
if __name__=='__main__':
 tests=[(k,int(v))for k in sys.argv[4].split(',') for v in sys.argv[5:]]
 with ThreadPoolExecutor(int(sys.argv[2])) as pool:list(pool.map(job,tests))

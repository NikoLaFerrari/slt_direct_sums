from ordsat import *
if __name__=='__main__':
 tests=sorted(set(int(l.split()[0]) for s in ['ordsmall2.log','ordlim33.log'] for l in open(s) if 'NONE' not in l))
 with ThreadPoolExecutor(int(sys.argv[2])) as pool:list(pool.map(test,tests))

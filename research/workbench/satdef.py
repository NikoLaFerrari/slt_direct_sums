from satplane import *
args=[('def-'+op+'-'+shape,shape,0xffffffff,10,False,False,op,240 if op.startswith('L') else 1200) for op in ['L','LEAF','L1','U','D'] for shape in ['AA','AB','BB','BC','CC','AC']]
with ThreadPoolExecutor(5) as pool:list(pool.map(solve,args))

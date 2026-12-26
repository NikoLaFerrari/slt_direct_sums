from satplane import *
args=[('low-'+shape,shape,38761303,0,False,True,(19,),150) for shape in ['AB','AC','AD','BB','BC','CC','CD','DC','DD']]
args+=[('all-'+shape,shape,0xffffffff,10,False,True,(15,),400) for shape in ['AA','AB','AC','BB','BC','CC']]
with ThreadPoolExecutor(5) as pool:list(pool.map(solve,args))

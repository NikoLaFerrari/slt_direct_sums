from pathlib import Path
import qtport
import sys
if __name__=='__main__':
   args=[]
   for ln in open('ttAA.log'):
       name,r,t,*_=ln.split()
       if r=='20':args.append((float(t),(0,int(name.split('-')[-1]),'AA',140,True,'sp')))
   args.sort(reverse=True)
   qtport.run([x for t,x in args],int(sys.argv[1]))

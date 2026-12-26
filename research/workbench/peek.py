from strongLP import *
def inspect(s,mi=0):
 lp,q=split(*s)
 f=sum(q['N'](k,l) for k,l in q['pairs'])
 r=lp.solve((1 if mi else -1)*f)
 if r.status==2:
  print(s,'infeasible');return
 print(s,'N',f(r.x),'C',sum(q['C'](k,l)(r.x) for k,l in q['pairs']))
 for k,l in q['pairs']:
  if q['N'](k,l)(r.x)>1e-5:
   dd=[q[key](k,l)(r.x) for key in ['N','C','ID','IT','UD','UT','LD','LT']]
   print(k,l,' '.join('%.2f'%v for v in dd), '|',' '.join('%.2f'%sum((v(r.x) for j in q['JS'] for d,e,f,v in q['terms'][k,l,j] if d+e+f+j==a),0) for a in range(4)))
 print('g',[(tuple(a for i,a in enumerate(term) if i in [i0 for i0,v in enumerate([s[2],s[0],s[0],s[1],s[1],s[3]+s[4]]) if v]),float(round(v(r.x),2))) for term,v in q['gs'].items() if v(r.x)>1e-5])
if __name__=='__main__':
 for s in sys.argv[1:]:
  inspect(tuple(map(int,s[:5])),len(s)>5)

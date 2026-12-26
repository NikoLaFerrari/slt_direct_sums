from cubeplus import *
def show(s,mode='sghf',obj=''):
 lp,q=split(*s);implied(lp,q,mode);jj=forcestar(lp,q,mode)
 def fm(j):
  return sum(q[j](k,l) for k,l in q['pairs'])
 f=fm('N') if obj=='min' else -fm("N") if obj=="max" else fm("C") if obj=='C' else E()
 if 'o' in mode:
  from projectplus import cost
  cost(lp,q,mode)
 r=lp.solve(f);print(s,mode,r.status)
 if r.status:return
 v=lambda a:round(a(r.x),2)
 def P(*fun):return ' '.join(f'{v(fm(j)):7.2f}' for j in fun)
 print(' k l   N       C       UD      UT      LD      LT      ID      IT      E0      i')
 J=['N','C','UD','UT','LD','LT','ID','IT']
 print(' * *',P(*J),v(fm('IT')-fm('LT')))
 for k,l in q['pairs']:
  if not v(q['N'](k,l)):continue
  print(f'{k:2} {l}', ' '.join(f'{v(q[j](k,l)):7.2f}' for j in J),f'{v(q["IT"](k,l)-q["LT"](k,l)):6.2f}', [v(q['ca'](k,l,i)) for i in range(s[2]+1)])
 print('G',[v(q['gsums'](lambda *idx:int(sum(idx)==r))) for r in range(4)])
if __name__=='__main__':
 for key in sys.argv[2:]:show(tuple(map(int,key)),sys.argv[1],'min')


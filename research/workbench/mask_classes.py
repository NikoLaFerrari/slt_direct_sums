from collections import Counter
import json
from itertools import product
def symbol(a):
 return {(4,):'C',(3,):'C',(1,1,1):'P',(1,1,1,1):'Q',(1,1,2):'T',(2,2):'B'}[tuple(sorted(Counter(a).values()))]
def name(p,s):return ''.join(sorted((symbol(t[s]) for t in p),key='PQ TBC'.index))
def number(p,s):
 tys=[symbol(t[s]) for t in p]; out=[symbol(t[1-s]) for t in p]
 return sum(x in 'PQ' and y in 'PQ' for x,y in zip(tys,out))
def categories(ps):
 c=Counter();names=Counter()
 for p in ps:
  s=[name(p,i) for i in range(2)]
  u=[(shape.count('P'),shape.count('Q')) for shape in s]
  c[(tuple(sorted(u)),number(p,0))]+=1
  for x in set(s):names[(x,number(p,0))]+=1
 return c,names
if __name__=='__main__':
 ps=json.load(open('project/search/profiles3063.json'))
 c,names=categories(ps)
 print(c)
 print(sorted((k,v) for k,v in names.items() if k[0].startswith('PP')))
 print([len([p for p in ps if all(name(p,i) not in ['PP'+'T'*j+'B'*(6-j) for j in range(2,t+1)] for i in range(2))]) for t in range(2,7)])

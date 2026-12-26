from trycy import *
Y=readY('sqy3.json')
def punct(v,j):
 return tuple((x,j) if x else (0,0) for x in v)
def petal(copies=2):
 return [(j,*(2*j+x if x else 0 for x in w))for j in range(copies)for w in Y]
if __name__=="__main__":
 print('size',len(Y),deg(Y),construct.dimension(Y))
 for a in range(2,7):
  V=petal(a)
  print(a,len(V),construct.active_counts(V),construct.dimension(V),len(construct.Product(V,V).solve()))
 Path('petal2.json').write_text(json.dumps(petal()))
 Path('petal3.json').write_text(json.dumps(petal(3)))


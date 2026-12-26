from scipy.optimize import linprog
from fractions import Fraction
from itertools import combinations
# nonnegative vars m n C4 C5 h, maximize slack = 7/6 C-269/3 -16m-8n-h
A=[
 [8,0,0,-1,0,-64],
 [2,-10,1,0,0,42],
 [8,0,1,0,0,198],
 [-26,0,0,1,0,0],
 [-16,1,0,1,0,35],
 [-4,-6,1,1,0,182],
 [0,0,1,1,0,262],
 [0,0,0,5,-13,0],
 [0,13,0,10,-13,455],
]
for skip in [(4,5,6,8),(4,5,8),(3,5,6,8),(4,5,6,7,8),(5,6,7,8),(3,4,5,6,8)]:
 R=[v for i,v in enumerate(A) if i not in skip]
 r=linprog([96,48,-7,-7,6], [a[:-1]for a in R],[a[-1]for a in R],options={'threads':1})
 print(skip,'slack',round((-r.fun-538)/6,2),r.x.round(2),[str(Fraction(float(-x)).limit_denominator()) for x in r.ineqlin.marginals])

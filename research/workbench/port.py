# Shared helpers for the scratch searches on slot permutations.
from quicksolver import *
def readsets(path):
 for line in open(path):
  if line.strip():
   yield [tuple(map(int,u)) for u in line.split()]
def summary(T):
 T=list(T)
 return len(T),construct.active_counts(T),[len(v) for _,v in construct.projections(T,4)]

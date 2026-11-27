from pathlib import Path
from runpy import run_path
from itertools import product
from collections import Counter
from math import prod
from fractions import Fraction as F
p=Path(__file__).resolve().parent
d=run_path(str(p/"verify_c15_n6_three_edge_mixed_sign.py"))
o1,o2,route,weights=(d[x] for x in ("o1","o2","route","weights"))
def count4(tail,head):
  out=Counter()
  for x in product(range(-4,5),repeat=4):
    y=(x[0],x[1],x[2]+3,x[3])
    k=route((0,0,0,0),x,tail)+route(x,y,(2,))-route((0,0,3,0),y,head)
    out[k]+=prod(weights[i+4] for i in x)
  return out
assert count4(o1,o1)==d["E"] and count4(o2,o1)==d["F2"]
d1,d3=d["d1"],d["d3"]
assert 0<d1[0]+d3[0]<d1[1]+d3[1]<d1[1]<F(3,1000)
R=21;n=43**4
assert 24*n*R<=(12*n*R+1)*(2*R+1)
T=24*n; p=F(1,T**4)
assert p < F(23,10**33)
# For q < .003, exp(q)<1.01, p_logistic(1-p_logistic) > 1/6.
x=F(101,100)
assert 1/(1-F(3,1000))<x
assert x/(1+x)**2>F(1,6)
print("fourth exact native counts match, stale sign flip no longer present, whole-label evidence mass bounded")

from itertools import product
from fractions import Fraction as F
from math import log
N=6; X=list(product(range(N),repeat=3)); q=6*len(X); k=F(2592,20735); r=6*k
def shift(x,i): return tuple((a+int(i==j))%N for j,a in enumerate(x))
def face(x,i,j):return {(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)}
faces=[(x,i,j,face(x,i,j)) for x in X for i,j in ((0,1),(0,2),(1,2))]
pick=[(x,i,j,e) for x,i,j,e in faces if (i,j)==(0,1) and x[0]%2==x[1]%2==0]
E=set.union(*(p[3] for p in pick))
assert len(pick)==54 and len(E)==216
assert all(p in pick or p[3]-E for p in faces)
assert all(len({shift(x,j) for j in range(3)}|{tuple((a-int(i==j))%N for i,a in enumerate(x)) for j in range(3)})==6 for x in X)
assert q*6*k*k/(2*r*r)==108
Z=1.; t=1.
for n in range(1,100):
    t*=16/(n*(n+1)); Z+=t
lg=54*log(Z)+108*log(float(1-r*r))
print('PASS exact incidence, distinct neighbors, trace coefficient. Approx log lower:',lg)
print('same lower with Wilson constant shift:',lg-8*len(faces))

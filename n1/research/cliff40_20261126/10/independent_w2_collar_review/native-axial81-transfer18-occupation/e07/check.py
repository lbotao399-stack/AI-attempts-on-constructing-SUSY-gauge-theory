from fractions import Fraction as Q
from itertools import combinations
from math import comb
import json
# Exact 4-mode diagonal-Y identity; subsets carry small nonzero Pfaffians.
V=range(4); y=[Q(1,5),Q(2,7),Q(1,3),Q(5,13)]
a={(0,1):Q(1,16),(0,2):Q(2,17),(0,3):Q(1,23),(1,2):Q(1,9),(1,3):-Q(3,19),(2,3):Q(1,5)}
def pf(t):
 if not t:return 1
 if len(t)%2:return 0
 return sum((-1)**(k+1)*a[t[0],t[k]]*pf(t[1:k]+t[k+1:]) for k in range(1,len(t)))
def prod(xs):
 r=Q(1)
 for t in xs:r*=t
 return r
for z in (1,2,8):
 full=sum(z**len(i)*sum(prod(y[j] for j in s)*pf(tuple(j for j in i if j not in s))**2 for n in range(len(i)+1) for s in combinations(i,n)) for k in range(5) for i in combinations(V,k))
 closed=prod(1+z*t for t in y)*sum(z**len(t)*pf(t)**2/prod(1+z*y[j] for j in t) for k in (0,2,4) for t in combinations(V,k))
 assert full==closed
d=1296; J=648
# Trace M / d <= 17/56: 1st odd trace zero; second moment per dof=6; ||H||<=6.
assert Q(1,4)*(1+Q(6,64)/(1-Q(36,64)))==Q(17,56)
assert Q(8**2*24,2)/(1+Q(56,85))**2<280
assert sum(Q(1,prod(range(1,k+1))) for k in range(5))+Q(1,120)*Q(6,5)<Q(11,4)
A=sum((n+1)**2 for n in [2,4,6,8])
diag={r:sum(comb(J,j)*A**j for j in range(r+1)) for r in range(4)}
assert diag[3]==199115191682785
core=Q(24,7)**d*Q(11,4)**280
checks=[]
for r,k,u,m in [(0,1120,194,194),(3,1120,180,180),(0,1200,267,267),(3,1200,252,252)]:
 assert diag[r]*core*10**u<8**k
 assert 12*diag[r]*core*10**m<8**(k+1)
 checks.append(dict(support_cut=r,occupation_floor=k,unmarked_lt_10_neg=u,native_marked_lt_10_neg=m))
print(json.dumps(dict(exact_4_mode_z=[1,2,8],diag=diag,checks=checks)))

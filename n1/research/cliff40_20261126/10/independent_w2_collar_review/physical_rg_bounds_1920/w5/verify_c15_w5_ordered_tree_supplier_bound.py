from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations
from functools import lru_cache

def cardinal(d):
    if d==0:return 1
    return sum(comb(4,k)*2**k*comb(d-1,k-1) for k in range(1,min(4,d)+1))
def series(p,r):
    values=[cardinal(k+1)*(k+2)**p for k in range(p+4)]
    out=F(1);i=0
    while values:
        out+=values[0]*r**(i+1)/(1-r)**(i+1)
        values=[b-a for a,b in zip(values,values[1:])]
        i+=1
    return out
def trees(n):
    if n==1:return 1
    edges=list(combinations(range(n),2));count=0
    for es in combinations(edges,n-1):
        reach={0}
        for _ in range(n):
          reach|={y for x,y in es if x in reach}|{x for x,y in es if y in reach}
        count+=len(reach)==n
    return count
for n in range(1,6):assert trees(n)==(1 if n==1 else n**(n-2))
assert series(0,F(1,2))==81
S=series(4,F(1,2))
# Rooted 4D weighted distance: check original shell, exact rational infinite sum.
def envelope(j,P,theta,z,C,r):
    @lru_cache(None)
    def st(k,m):
        if k==0:return int(m==0)
        if not 1<=m<=k:return 0
        return m*st(k-1,m)+st(k-1,m-1)
    A=4*z*C*series(P*j,r)
    return theta**j*sum(st(j,m)*(m+1)**(m-1)*A**m for m in range(1,j+1))
assert S>81
print("exact rooted 4D kernel P*j=4 at exp(-distance/scale)=1/2:",S)
amb=envelope(2,2,F(1,100),F(1),F(1),F(1,2))
print("illustrative j=2 envelope, no physical supplier:",amb)
assert amb>1
# Direct exact normalized contact check (fixed 3-state symbolic raw law).
w=(F(1),F(2),F(1)); O=(F(1),F(2),F(4))
a=(F(-1),F(1,2),F(0));b=(F(1,3),F(1),F(1,))
t=(F(3),F(-1,5),F(2))
def M(*xs):
 u=[]
 for vv in zip(w,*xs):
    y=F(1)
    for x in vv:y*=x
    u.append(y)
 return sum(u)/sum(w)
def cov(x,y):return M(x,y)-M(x)*M(y)
def cen(x):return tuple(v-M(x) for v in x)
pq=tuple(x*y+z for x,y,z in zip(a,b,t))
quotient=M(O,pq)-M(O)*M(pq)-M(a)*M(O,b)-M(b)*M(O,a)+2*M(a)*M(b)*M(O)
assert quotient==cov(O,t)+M(cen(O),cen(a),cen(b))
assert quotient != M(cen(O),cen(a),cen(b))
print("rooted combinatorics and same-normalizer ordered contact passed")

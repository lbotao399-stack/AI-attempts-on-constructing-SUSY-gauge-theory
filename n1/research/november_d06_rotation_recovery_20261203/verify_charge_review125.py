"""Independent ordinary-walk Perron bound and rooted/exterior arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial
V=[(0,0,0),(1,0,0),(1,1,0),(0,1,0),(-1,0,0),(-1,-1,0),(0,-1,0)]
edges={(0,1),(1,2),(2,3),(0,3),(0,4),(4,5),(5,6),(0,6)}
adj=[[int(tuple(sorted((i,j))) in edges) for j in range(7)] for i in range(7)]
v=[1000,639,527,639,639,527,639];Av=[sum(a*b for a,b in zip(row,v)) for row in adj]
disp={tuple(a-b for a,b in zip(x,y)) for x in V for y in V}
G={d:F(0) for d in disp};C=Counter({(0,0,0):1})
steps=[tuple((i==a)*s for i in range(3)) for a in range(3) for s in (-1,1)]
for n in range(41):
 for d in disp:G[d]+=F(C[d],8**n)
 if n==40:break
 D=Counter()
 for x,k in C.items():
    for s in steps:D[tuple(a+b for a,b in zip(x,s))]+=k
 C=D
tail=4*F(3,4)**41
for i,x in enumerate(V):
 row=sum((G[tuple(a-b for a,b in zip(x,y))]+tail)*z for y,z in zip(V,Av))
 assert row<F(406,100)*v[i]
d=lambda w:(w+1/w)/2-1
assert F(406,800)*d(F(575,100))+3*d(F(103,100))<F(998,1000)
def log_low(x,n=70):
    k=0
    while x>=2:x/=2;k+=1
    def z(y):
        a=(y-1)/(y+1);return 2*sum(a**(2*m+1)/F(2*m+1) for m in range(n))
    return z(x)+k*z(F(2))
t=F(1,100);S=F(2141,10000)
assert log_low(F(103,100))-F(3,2)*t>F(14,1000)
assert S*(log_low(F(575,100))+t/2)-4*F(1316,1000)*t*t>F(3,8)
assert F(501,1000)*F(21,8)<F(1316,1000)
# rooted two-order leakage, arbitrary integer labels on simple ring
nr=0
for m in range(3,8):
 for js in product(range(4),repeat=m):
    ks=[abs(a-b)+(i%2) for i,(a,b) in enumerate(zip(js,js[1:]))]
    l=F(js[-1])-sum(F(i,m)*k for i,k in enumerate(ks,1))
    r=F(js[0])-sum(F(m-i,m)*k for i,k in enumerate(ks,1))
    assert max(l,r)>=F(sum(js),m)-(1-F(1,m))*sum(ks)
    nr+=1
print(f"PASS: independent degree-40 directed ordinary free Green 7-row bound, exact physical incidence/tube rate, {nr} rooted two-order guards")

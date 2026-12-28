from fractions import Fraction as F
from math import isqrt
from itertools import product
R=10**12

def sqrtlohi(q):
    assert q>=0
    k=isqrt((q.numerator*R*R)//q.denominator)
    return F(k,R),F(k+1,R)

C=[(F(1),F(1)),(F(-1),F(-1))]
n=1
while n<16:
    n*=2
    L=[]
    for k in range(n//2+1):
        lo,hi=C[k]
        L.append((sqrtlohi((1+lo)/2)[0], sqrtlohi((1+hi)/2)[1]))
    L[0]=(F(1),F(1))
    L[-1]=(F(0),F(0))
    C=L+[(-L[n-k][1],-L[n-k][0]) for k in range(n//2+1,n+1)]

# cos decreases on [0,pi]. Clip a=1-cos to its exact physical range.
boxes=[(max(F(0),1-C[j][1]),min(F(2),1-C[j+1][0])) for j in range(n)]
lower_sum=0
for Box in product(boxes,repeat=4):
    l=[q[0] for q in Box]
    h=[q[1] for q in Box]
    l1,l2,l3,l4=l
    h1,h2,h3,h4=h
    Xl=2*sum(l)
    Xh=2*sum(h)
    if Xl==0:
        lower_sum-=3*R
        continue
    El=sqrtlohi(1+2*sum(l[i]*l[j] for i in range(4) for j in range(i)))[0]
    Eh=sqrtlohi(1+2*sum(h[i]*h[j] for i in range(4) for j in range(i)))[1]
    Nl=2*(1-h1/2)*(1-h2/2)*(l1+l2)
    Nh=2*(1-l1/2)*(1-l2/2)*(h1+h2)
    Bh=h1+h2+h4
    c3h=1-l3
    ss=F(1) if l3<=1<=h3 else max(l3*(2-l3),h3*(2-h3))
    positive=Nl/Xh*max(F(0),1-c3h/(El if c3h>=0 else Eh))
    negative=6*Nh*Bh*ss*max(F(0),c3h)/(Xl*Xl*El**3)
    bound=positive-negative
    lower_sum+=(bound.numerator*R)//bound.denominator
ans=F(lower_sum,R*n**4)
print(n**4,lower_sum,ans)
assert ans>F(1,50)

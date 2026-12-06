from fractions import Fraction as F
from itertools import combinations,product
def add(P,Q):
    R=P.copy()
    for k,v in Q.items():R[k]=R.get(k,F(0))+v
    return {k:v for k,v in R.items() if v}
def scale(P,c):return {k:c*v for k,v in P.items() if c*v}
def prod(P,Q):
    R={}
    for a,p in P.items():
      for b,q in Q.items():
        if a&b:continue
        n=sum(1 for i in range(6) if a>>i&1 for j in range(i) if b>>j&1)
        k=a|b;R[k]=R.get(k,F(0))+(-1)**n*p*q
    return {k:v for k,v in R.items() if v}
def delta(P,B):
    R={}
    for m,v in P.items():
      I=[i for i in range(6) if m>>i&1]
      for a,b in combinations(range(len(I)),2):
        i,j=I[a],I[b];k=m^(1<<i)^(1<<j)
        R[k]=R.get(k,F(0))+(-1)**(b-a-1)*B[i][j]*v
    return {k:v for k,v in R.items() if v}
def expdelta(P,B,sign):
    R=P.copy();T=P
    for j in range(1,4):
        T=scale(delta(T,B),F(sign,j));R=add(R,T)
    return R
def expectation(P,B):return expdelta(P,B,1).get(0,F(0))
nc=ng=0
for a,b,c in product(range(-1,2),repeat=3):
    B=[[F(0) for _ in range(6)] for _ in range(6)]
    for i,j in combinations(range(6),2):
       B[i][j]=F(((i+2*j+3*a+b*c)%7)-3); B[j][i]=-B[i][j]
    X=[[B[i][j] if (i<3)!=(j<3) else F(0) for j in range(6)] for i in range(6)]
    for p in range(1,8):
      for q in range(1,8):
        P={p:F(1)};Q={q<<3:F(1)}
        WP,WQ=expdelta(P,B,-1),expdelta(Q,B,-1)
        assert expectation(WP,B)==0 and expectation(WQ,B)==0
        assert expectation(prod(WP,WQ),B)==expectation(prod(P,Q),X)
        nc+=1
    E=[[F(0) for _ in range(6)] for _ in range(6)]
    for signs in product((-1,1),repeat=6):
      S=[[signs[i]*signs[j]*B[i][j] for j in range(6)] for i in range(6)]
      for i,j in combinations(range(6),2):
        err=F((i+j+a)%3-1,100)
        S[i][j]+=err;S[j][i]-=err
      for i in range(6):
       for j in range(6): E[i][j]+=F(signs[i]*signs[j],64)*S[i][j]
    assert all(E[i][j]==B[i][j] for i in range(6) for j in range(6));ng+=1
def mul(a,b):return (a[0]*b[0]-F(5,4)*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def ad(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(a,c):return tuple(c*x for x in a)
x=(F(1),F(1)); xx=mul(x,x)
assert ad(ad(sc(xx,2),sc(x,-4)),(F(9,2),0))==(0,0)
assert xx[0]==-F(1,4)
assert sc(xx,-12)!=(0,0)
print('PASS',nc,'whole group Wick cross checks,',ng,'endpoint average checks, 3 exact complex pole checks')

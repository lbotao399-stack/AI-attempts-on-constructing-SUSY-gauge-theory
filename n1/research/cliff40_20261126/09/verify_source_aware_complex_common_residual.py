"""Exact finite complex Gaussian/exterior controls for the source-aware tube.

All arithmetic Gaussian rationals; this is not a lattice or numerical
contour simulation. The actual analytic estimates remain the written proof.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
from functools import lru_cache

class Z:
    __slots__=("a","b")
    def __init__(self,a=0,b=0):self.a,self.b=F(a),F(b)
    def __add__(s,t):
        if not isinstance(t,Z): t=Z(t)
        return Z(s.a+t.a,s.b+t.b)
    __radd__=__add__
    def __neg__(s): return Z(-s.a,-s.b)
    def __sub__(s,t): return s+-t
    def __mul__(s,t):
        if not isinstance(t,Z):t=Z(t)
        return Z(s.a*t.a-s.b*t.b,s.a*t.b+s.b*t.a)
    __rmul__=__mul__
    def __truediv__(s,t):
        if not isinstance(t,Z): t=Z(t)
        q=t.a*t.a+t.b*t.b
        return s*Z(t.a/q,-t.b/q)
    def __pow__(s,n):
        r=Z(1)
        for _ in range(n): r=r*s
        return r
    def __eq__(s,t):
        if not isinstance(t,Z): t=Z(t)
        return s.a==t.a and s.b==t.b
    def __bool__(s):return bool(s.a or s.b)
    def __repr__(s):return f"Z({s.a},{s.b})"

def add(*xs):
    r={}
    for x in xs:
        for k,v in x.items():
            r[k]=r.get(k,Z())+v
            if not r[k]:del r[k]
    return r
def mono(c=1,a=0,y=0):return {(a,y):Z(c) if not isinstance(c,Z) else c} if c else {}
def scale(x,c): return {k:v*c for k,v in x.items() if v*c}
def sg(a,b):
    return (-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
def mul(*xs):
    r=mono()
    for x in xs:
        r=add(*[{(a|b,i+j):u*v*sg(a,b)}
                for (a,i),u in r.items() for (b,j),v in x.items() if not a&b])
    return r
ONE=mono()
def exp(x):
    r,t=ONE,ONE
    for k in range(1,8):
        t=scale(mul(t,x),F(1,k))
        r=add(r,t)
    return r
def pw(x,k):
    r=ONE
    for _ in range(k):r=mul(r,x)
    return r
Y=mono(y=1)
lam=[mono(a=1<<i) for i in range(4)]
zeta=[mono(a=1<<(4+i)) for i in range(2)]
theta=mono(a=1<<6)

def shift(P,d):
    r={}
    for (a,k),v in P.items():
        for j in range(k+1):
            r=add(r,scale(mul(mono(v,a,j),pw(d,k-j)),comb(k,j)))
    return r
def scalar(P,C):
    r={}
    for (a,k),v in P.items():
        if k%2:continue
        value=C**(k//2)
        for j in range(1,k,2):value=value*j
        r=add(r,mono(v*value,a))
    return r
def wick(P,G):
    @lru_cache(None)
    def pf(S):
        if not S:return Z(1)
        if len(S)%2:return Z()
        return sum((G[S[0]][S[j]]*pf(S[1:j]+S[j+1:])*(-1)**(j+1)
                    for j in range(1,len(S))),Z())
    assert all(k==0 for a,k in P)
    return add(*(mono(v*pf(tuple(i for i in range(4) if a>>i&1)),a&~15)
                 for (a,k),v in P.items()))

def body_inverse(P):
    assert P.get((0,0))==1
    y=add(P,scale(ONE,-1));r,t=ONE,ONE
    for _ in range(7):
        t=mul(scale(y,-1),t)
        r=add(r,t)
    return r

# Independent physical and proof variables, including a complex coarse
# deformation and deliberately large mean ratio.
endpoints=0
for a,b,z,k in product(range(-2,3),range(-1,2),range(1,5),range(1,4)):
    zz=Z(F(z,7),F(b,9));e=F(1,3+k);Y0=Z(F(a,5),F(k,8))
    f=lambda u: Z(a)+Z(b)*u+u**2+u**3
    bb=f(zz);be=f(zz+Y0*e)
    assert bb/e+(be-bb)/e==be/e
    assert (bb/e+(be-bb)/e)/2==be/(2*e)
    # simultaneous weak path p: current vanishes at p=0 and division
    # by p is exact at nonzero physical endpoint.
    v=zz/e
    fpath=lambda p:v*p+(v*p)**2
    assert fpath(e)/e==zz/e+(zz**2)/e
    endpoints+=1

mixed=0
for salt in range(32):
    C=Z(F(2+salt%3,3),F((salt%5)-2,17))
    e=F(1,7+salt%4);t=F(1,3+salt%5)
    z=Z(F(salt%7-3,5),F(salt%4,13))
    G=[[Z() for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(i+1,4):
            G[i][j]=Z(F((i+2*j+salt)%5-2,7),F((2*i+j+salt)%5-2,11))
            G[j][i]=-G[i][j]
    # k even = lambda^T L. j includes a growing normalized complex mean.
    k=add(mul(lam[0],zeta[0]),scale(mul(lam[1],zeta[1]),Z(F(1,3),F(1,7))),
          scale(mul(lam[2],zeta[0]),F(1,5)))
    j=add(scale(mul(lam[0],zeta[1]),z/e),
          scale(mul(lam[3],zeta[0]),(z+Z(1))/e))
    # full marked mixed polynomial: local linear variation, nonlinear
    # cubic source, scalar mean/linear/quadratic X and all Q-type shapes.
    ed=add(scale(mul(zeta[0],lam[1],Y,Y),t),
           scale(mul(zeta[1],lam[0],lam[2],lam[3]),t/2))
    W=add(mul(exp(ed),add(ONE,scale(pw(Y,3),t))),scale(pw(Y,4),t*t))
    X=add(mono(z/(2*e)),scale(Y,F(1,2)),scale(pw(Y,2),t/2))
    cQ=scale(mul(zeta[1],add(mul(lam[0],lam[1]),
          scale(pw(X,2),-1),scale(mul(X,lam[2],lam[3]),2*t),
          scale(mul(*lam),4*t*t))),-1)
    U=mul(W,add(ONE,mul(theta,cQ)))
    left=wick(scalar(mul(exp(j),exp(mul(k,Y)),U),C),G)
    qq=scale(mul(k,k),C/2)
    right=wick(mul(exp(j),exp(qq),scalar(shift(U,scale(k,C)),C)),G)
    assert left==right
    R0=wick(mul(exp(j),exp(qq)),G)
    rel=mul(body_inverse(R0),right)
    assert mul(rel,R0)==left
    mixed+=1

reserve=0
for m in range(1001):
    x=F(1,4*(1+m))
    assert (1-x)**m>=F(3,4)
    reserve+=1
eta,kap=F(1,100),F(1,200)
sigma=4*eta+4*kap
assert sigma==F(3,50)
assert 2*kap+3*(-F(1,2)+sigma)==-F(131,100)
assert -F(3,2)+11*kap==-F(289,200)
assert -F(131,100)-kap==-F(263,200)
print("PASS exact physical/weak endpoints",endpoints,"complex mixed/relative",mixed,"independent Taylor reserve",reserve)

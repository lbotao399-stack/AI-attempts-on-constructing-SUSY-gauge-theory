from fractions import Fraction as F
from random import Random
from itertools import product
from math import factorial
rng=Random(487)
I=(F(1),F(0),F(0),F(0)); zero=(F(0),)*4
def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sc(a,r):return tuple(x*r for x in a)
def conj(h,a):return mul(mul(h,a),inv(h))
def qsmall():
    r=tuple(F(rng.randint(-5,5),40) for _ in range(3)); s=sum(x*x for x in r)
    return ((1-s)/(1+s),*(2*x/(1+s) for x in r))
def lie():return (F(0),*(F(rng.randint(-5,5),7) for _ in range(3)))
def exp2(a,b=zero): return [I,a,add(b,sc(mul(a,a),F(1,2)))]
def pmul(a,b):
    out=[zero]*3
    for j in range(3):
        for k in range(3-j):out[j+k]=add(out[j+k],mul(a[j],b[k]))
    return out
for _ in range(1000):
    # actual compact angular-half branch and identity/full branches: exact bi-end
    s=qsmall(); q=mul(s,s); R=qsmall(); A=qsmall(); B=qsmall(); V=mul(q,R)
    Vp=mul(mul(A,V),inv(B)); Rp=mul(mul(A,R),inv(B))
    assert mul(Vp,inv(Rp))==conj(A,q)
    for c in (q,s,I):
        assert mul(conj(A,c),Rp)==mul(mul(A,mul(c,R)),inv(B))
    # root-to-end forest inverse frames, raw and hybrid; clip result C then outer u_U
    ru,rv=qsmall(),qsmall(); eu,ev=qsmall(),qsmall()
    kx,ky,hx,hy=(qsmall() for _ in range(4)); W=qsmall()
    # preclip hybrid matrix in root frame, actual original repaired input derived from it
    V=mul(mul(rv,mul(q,W)),inv(ev))
    Vp=mul(mul(hx,V),inv(hy)); Wp=mul(mul(kx,W),inv(ky))
    rvp=mul(mul(hx,rv),inv(kx)); evp=mul(mul(hy,ev),inv(ky))
    rup=mul(mul(hx,ru),inv(kx)); eup=mul(mul(hy,eu),inv(ky))
    vp=mul(mul(inv(rvp),Vp),evp)
    assert mul(vp,inv(Wp))==conj(kx,q)
    out=mul(mul(ru,mul(s,W)),inv(eu)); outp=mul(mul(rup,mul(conj(kx,s),Wp)),inv(eup))
    assert outp==mul(mul(hx,out),inv(hy))
    # noncommuting quadratic gauge BCH exact in formal truncated series
    phi=lie(); c=lie(); d=lie()
    P=pmul(pmul(exp2(phi),exp2(c,d)),exp2(neg(add(phi,c))))
    assert P[1]==zero
    assert P[2]==add(d,sc(add(mul(phi,c),neg(mul(c,phi))),F(1,2)))
for _ in range(500):
    c=[F(rng.randint(-5,5),7) for i in range(4)]
    D=[[F(rng.randint(-5,5),7) for j in range(4)] for i in range(4)]
    D=[[D[i][j]+D[j][i] for j in range(4)] for i in range(4)]
    x=[rng.randint(-8,8) for i in range(4)]
    phi=lambda x:sum(ci*xi for ci,xi in zip(c,x))+F(1,2)*sum(x[i]*D[i][j]*x[j] for i in range(4) for j in range(4))
    for mu in range(4):
        y=x.copy();y[mu]+=1
        assert phi(y)-phi(x)==c[mu]+sum(D[mu][j]*(x[j]+F(int(j==mu),2)) for j in range(4))
for d in range(2,7):
    for q in product((1,2,3),repeat=d):
        kill=(d==2 and (1 in q or q==(2,2))) or (d==3 and q.count(1)>=2 and max(q)<=2) or (d==4 and q==(1,1,1,1))
        assert kill or sum(q)>=5
# Exact even Gaussian moment in one coordinate with polynomial derivative at fixed output.
def moment(n):
    if n%2:return 0
    return factorial(n)//(2**(n//2)*factorial(n//2))
for _ in range(400):
    # first noise direction Z times a polynomial of even density score
    p=[F(rng.randint(-5,5),7) for j in range(6)]
    assert sum(c*moment(2*j+1) for j,c in enumerate(p))==0
print('PASS 1000 exact bi-end clip/common-field and noncommuting BCH; 2000 affine midpoint gradients; all 1089 Ward power types; 400 even-score odd moment checks')

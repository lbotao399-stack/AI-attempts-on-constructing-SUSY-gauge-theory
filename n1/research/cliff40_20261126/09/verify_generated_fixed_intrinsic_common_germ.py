"""Exact finite algebra/geometry checks, not a physical lattice simulation."""
from fractions import Fraction as F
from random import Random
from math import prod
from itertools import product
R=Random(14320822)

# Normalized exact moments of a uniform 3-ball of radius 1. Odd vanish.
# E[X_1^(2a)X_2^(2b)X_3^(2c)] = (product (2a_i-1)!!)/(5*7*...(2n+3)).
def odddf(n):
    return prod(range(1,n+1,2))
def moment(I):
    if any(i%2 for i in I):return F(0)
    n=sum(I)//2
    return F(prod(odddf(i-1) for i in I),prod(range(5,2*n+4,2)))
one3={(0,0,0):F(1)}
def padd(a,b):
    c=dict(a)
    for i,v in b.items():
        c[i]=c.get(i,F(0))+v
        if not c[i]:del c[i]
    return c
def pmul(a,b):
    c={}
    for i,u in a.items():
        for j,v in b.items():c=padd(c,{tuple(x+y for x,y in zip(i,j)):u*v})
    return c
def ppow(a,n):
    p=one3
    for _ in range(n):p=pmul(p,a)
    return p
def rotation(q):
    w,x,y,z=q;s=sum(v*v for v in q)
    return [[F(w*w+x*x-y*y-z*z,s), F(2*(x*y-w*z),s),F(2*(x*z+w*y),s)],
            [F(2*(x*y+w*z),s), F(w*w-x*x+y*y-z*z,s),F(2*(y*z-w*x),s)],
            [F(2*(x*z-w*y),s), F(2*(y*z+w*x),s),F(w*w-x*x-y*y+z*z,s)]]
count=0
for _ in range(36):
    q=tuple(R.randrange(-4,5) for _j in range(4))
    if not any(q):q=(1,0,0,0)
    O=rotation(q)
    assert all(sum(O[i][k]*O[j][k] for k in range(3))==int(i==j) for i,j in product(range(3),repeat=2))
    linears=[{tuple(int(k==j) for k in range(3)):O[i][j] for j in range(3)} for i in range(3)]
    for I in product(range(5),repeat=3):
        if sum(I)>5:continue
        P=one3
        for j in range(3):P=pmul(P,ppow(linears[j],I[j]))
        assert sum(c*moment(J) for J,c in P.items())==moment(I)
        count+=1
print('PASS fixed 3-ball exact rational rotation and polynomial moment controls:',count)

# Real two distinct proof subdomains: exact integral over ONE fixed domain,
# including remainder, independent of proof cube. Negative: cube alone differs.
def intpoly(P,a,b):
    return sum(c*(b**(k+1)-a**(k+1))/F(k+1) for k,c in enumerate(P))
for _ in range(500):
    P=[F(R.randrange(-8,9),3) for _j in range(6)]
    r=F(R.randrange(1,6));c1=F(R.randrange(-5,6),20)*r;c2=F(R.randrange(-5,6),20)*r;h=r/4
    full=intpoly(P,-r,r)
    for a in (c1,c2):
        assert intpoly(P,-r,a-h)+intpoly(P,a-h,a+h)+intpoly(P,a+h,r)==full
assert intpoly([0,1],F(-1,4),F(1,4))!=intpoly([0,1],F(0),F(1,2))
print('PASS 500 fixed-domain exact proof-split identities +1 moving-cut negative')

# Exact commutative even exterior proxy incl single mark. Same-law
# true normalized relative log includes both outside cut and real inside masks.
def add(a,b):
    c=dict(a)
    for i,v in b.items():
        c[i]=c.get(i,F(0))+v
        if not c[i]:del c[i]
    return c
def sc(a,v):return {i:x*v for i,x in a.items() if x*v}
def mul(a,b):
    c={}
    for i,u in a.items():
        for j,v in b.items():
            if not i&j:c=add(c,{i|j:u*v})
    return c
def sm(xs):
    c={}
    for x in xs:c=add(c,x)
    return c
one={0:F(1)}
def inv(a):
    b=a[0];x=add(sc(a,1/b),{0:-F(1)});p=one;s=one
    for n in range(1,4):
        p=mul(p,sc(x,-1));s=add(s,p)
    return sc(s,1/b)
def norm(a):return sc(a,1/a[0])
def lg(a):
    x=add(norm(a),{0:-F(1)});s={};p=one
    for n in range(1,4):
        p=mul(p,x);s=add(s,sc(p,F((-1)**(n+1),n)))
    return s
def productx(xs):
    p=one
    for x in xs:p=mul(p,x)
    return p
def randompoly(body):
    return add({0:body},sm({i:F(R.randrange(-4,5),20)} for i in range(1,8)))
for _ in range(400):
    w=[F(R.randrange(1,7)) for j in range(5)];K=[randompoly(F(1)) for j in w]
    good=[R.randrange(2) for j in w];inside=[1,1,1,0,0]
    fa=[[randompoly(F(1,20)) for l in range(3)] for j in w]
    ft=[[x if good[j] else randompoly(F(1,10)) for x in row] for j,row in enumerate(fa)]
    ia=[];it=[]
    for a,t in zip(fa,ft):
        A=productx(add(one,x) for x in a);T=productx(add(one,x) for x in t)
        partial={}
        for S in product((False,True),repeat=3):
            if any(S):partial=add(partial,productx(add(t[l],sc(a[l],-1)) if S[l] else add(one,a[l]) for l in range(3)))
        assert add(A,partial)==T
        ia.append(A);it.append(T)
    U=sm(sc(k,p) for k,p,c in zip(K,w,inside) if c)
    V=sm(sc(mul(k,i),p) for k,i,p,c in zip(K,ia,w,inside) if c)
    UF=sm(sc(k,p) for k,p in zip(K,w))
    VF=sm(sc(mul(k,i),p) for k,i,p in zip(K,it,w))
    EU=sm(sc(k,p) for k,p,c in zip(K,w,inside) if not c)
    EV=sm(sc(mul(k,add(t,sc(a,-1)) if c else t),p) for k,p,c,t,a in zip(K,w,inside,it,ia))
    assert add(U,EU)==UF and add(V,EV)==VF
    RU=add(one,mul(inv(U),EU));RV=add(one,mul(inv(V),EV))
    assert norm(UF)==mul(norm(U),norm(RU));assert norm(VF)==mul(norm(V),norm(RV))
    trueDelta=add(lg(VF),sc(lg(UF),-1));anDelta=add(lg(V),sc(lg(U),-1))
    assert add(anDelta,add(lg(RV),sc(lg(RU),-1)))==trueDelta
print('PASS 400 exact true/interior-mask/outer-cut full normalization and log controls')

# Actual fixed cube inside 3-ball margin, and stationary complex quadratic bound.
for _ in range(1000):
    r=F(R.randrange(1,20));a=[F(R.randrange(-1,2))*r/20 for j in range(3)]
    b=[F(R.randrange(-1,2))*r/8 for j in range(3)]
    assert sum(x*x for x in a)<=r*r/64 and sum((x+y)**2 for x,y in zip(a,b))<r*r
    P=F(R.randrange(1,9));Q=F(R.randrange(-5,6),10)
    u,v=F(R.randrange(-20,21),3),F(R.randrange(-20,21),3)
    assert P*(u*u-v*v)-2*Q*u*v>=P*u*u/2-(P+2*Q*Q/P)*v*v
print('PASS 1000 fixed intrinsic ball margin and complex side energy controls')

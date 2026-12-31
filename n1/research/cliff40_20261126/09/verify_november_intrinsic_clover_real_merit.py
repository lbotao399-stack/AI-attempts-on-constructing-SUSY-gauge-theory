#!/usr/bin/env python3
"""Exact rational algebra/combinatorics only; no physical numerical estimates."""
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial

# Quaternion convention 2T_a=-i sigma_a; e_i e_j=epsilon_ijk e_k-delta_ij.
def qadd(a,b): return tuple(x+y for x,y in zip(a,b))
def qscale(a,k): return tuple(k*x for x in a)
def qmul(a,b):
    s,x,y,z=a;t,u,v,w=b
    return (s*t-x*u-y*v-z*w,s*u+t*x+y*w-z*v,s*v+t*y+z*u-x*w,s*w+t*z+x*v-y*u)
def qinv(a): return (a[0],-a[1],-a[2],-a[3])
def qpow(v,n):
    u=(F(1),F(0),F(0),F(0))
    for _ in range(n): u=qmul(u,v)
    return u
# Formal exp(A)-exp(-A) over rational Lie algebra coefficients.
sinechecks=0
for coords in product(range(-2,3),repeat=3):
    a=(F(0),*map(F,coords))
    for n in range(11):
        c=qscale(qpow(a,n),F(1-(-1)**n,8*factorial(n)))
        l=qscale(qpow(a,n),F(1,4*factorial(n)) if n in (1,3) else F(0))
        rem=qadd(c,qscale(l,-1))
        if n<5: assert rem==(0,0,0,0)
        if n==5: assert rem==qscale(qpow(a,n),F(1,480))
        if n%2==0: assert rem==(0,0,0,0)
        sinechecks+=1
print("rational intrinsic Taylor face coefficients",sinechecks)

# Exact Grassmann masks with shared original tags.
def add(*ps):
    out={}
    for p in ps:
        for a,x in p.items(): out[a]=out.get(a,F(0))+x
    return {a:x for a,x in out.items() if x}
def scale(p,f): return {a:f*x for a,x in p.items() if f*x}
def mul(p,q):
    out={}
    for a,x in p.items():
        for b,y in q.items():
            if a&b: continue
            inv=sum((b & ((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
            c=a|b;out[c]=out.get(c,F(0))+(-1)**inv*x*y
    return {a:x for a,x in out.items() if x}
I={0:F(1)}
def exp(p):
    assert not p.get(0,0)
    cur=I;out=I
    for k in range(1,5):
        cur=scale(mul(cur,p),F(1,k))
        out=add(out,cur)
    assert not mul(cur,p)
    return out
def norm(p): return sum(abs(x)*F(3,2)**a.bit_count() for a,x in p.items())
checks=0
for ti,ai,c,d in product(range(-1,2),range(-2,3),[F(0),F(1,3),F(1),F(2,3)],range(-2,3)):
    T={3:F(ti),12:F(2),48:F(-1),192:F(1),5:F(1)}
    L={3:F(ai),12:F(-1),80:F(1)}
    A=scale(L,c);E=scale(add(T,scale(L,-1)),c);D=scale(T,1-c)
    assert add(A,E,D)==add(T)
    assert exp(T)==mul(mul(exp(A),exp(E)),exp(D))
    r=add(exp(E),scale(I,-1));b=add(exp(D),scale(I,-1))
    old={0:F(d)} if d else {}
    new=add(old,b,mul(old,b))
    assert mul(add(I,old),add(I,b))==add(I,new)
    assert norm(new)<=abs(d)+(1+abs(d))*norm(b)
    assert not new or old or b
    if c==1: assert not b
    checks+=1
print("exact shared-tag exponent and collision products",checks)

# Old and new event rosters: collision retains one actual typed address.
ownerchecks=0
for n in range(1,4):
    for old,cold in product(range(1<<n),repeat=2):
        for select in range(1<<n):
            forced=old|cold
            if select&~forced: continue
            # Any selected pointwise-nonzero grouped head is old or cold, once.
            assert select.bit_count()<=old.bit_count()+cold.bit_count()
            for fac in [F(1,1000),F(1,64)]:
                assert fac**select.bit_count()>=fac**((select&old).bit_count()+(select&cold).bit_count())
            ownerchecks+=1
print("distinct warning-address collision controls",ownerchecks)

# Literal clover paths in four dimensions: one face address has four bases,
# canonical unordered signed path-edge sets equal across based rotations.
geom=0
for N in [3,4,5]:
    def shift(x,axis,sign):
        y=list(x);y[axis]=(y[axis]+sign)%N;return tuple(y)
    for x in product(range(N),repeat=4):
        for mu,nu in combinations(range(4),2):
            dirs=[(mu,1),(nu,1),(mu,-1),(nu,-1)]
            y=x;edges=[];ys=[]
            for axis,sign in dirs:
                ys.append(y);z=shift(y,axis,sign)
                edges.append((y if sign==1 else z,axis,sign));y=z
            assert y==x
            for j in range(4):
                yy=ys[j];ee=[]
                for axis,sign in dirs[j:]+dirs[:j]:
                    zz=shift(yy,axis,sign);ee.append((yy if sign==1 else zz,axis,sign));yy=zz
                assert yy==ys[j] and set(ee)==set(edges)
                geom+=1
print("actual periodic face-base cyclic path controls",geom)

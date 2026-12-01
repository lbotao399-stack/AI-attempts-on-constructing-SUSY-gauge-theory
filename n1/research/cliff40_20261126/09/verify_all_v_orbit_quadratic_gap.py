"""Exact finite algebra controls for the actual orbit lower proof.
These finite rotations are not the continuous Haar distribution."""
from fractions import Fraction as F
from itertools import product

def quat(t,x,y,z): return tuple(map(F,(t,x,y,z)))
def mul(a,b):
    t,x,y,z=a; u,i,j,k=b
    return (t*u-x*i-y*j-z*k,t*i+x*u+y*k-z*j,t*j-x*k+y*u+z*i,t*k+x*j-y*i+z*u)
def inv(a): return a[:1]+tuple(-x for x in a[1:])
def ad(a,v): return mul(mul(a,(F(0),)+tuple(v)),inv(a))[1:]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def avg(xs): return tuple(sum(t)/len(xs) for t in zip(*xs))
def orb(t,s):
    return [(t,)+tuple(sign*s if i==j else F(0) for i in range(3))
            for j in range(3) for sign in (-1,1)]
def tr_ad(q): return sum(ad(q,tuple(F(i==j) for i in range(3)))[j] for j in range(3))

rads=[(F(0),F(1)),(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(12,13),F(5,13)),(F(1),F(0))]
vectors=[(F(1),F(2),F(3)),(F(2),F(-3),F(5)),(F(0),F(1),F(0))]
nrad=nvar=nind=nlog=0
for t,s in rads:
    O=orb(t,s); r=(4*t*t-1)/3
    for q in O:
        assert mul(q,inv(q))==quat(1,0,0,0)
        assert tr_ad(q)==4*t*t-1
        nrad+=1
    for v in vectors:
        z=[ad(inv(q),v) for q in O]
        mean=avg(z)
        assert mean==tuple(r*x for x in v)
        variance=sum(dot(sub(x,mean),sub(x,mean)) for x in z)/len(z)
        assert variance==(1-r*r)*dot(v,v)
        assert 1-r*r>=F(8,9)*(1-t*t)
        nvar+=1

# PSD energy ||a-b||²: diagonal blocks identity, cross -I.
for (t,s),(u,w) in product(rads,rads):
    for v0,v1 in product(vectors,vectors):
        a=[ad(inv(q),v0) for q in orb(t,s)]
        b=[ad(inv(q),v1) for q in orb(u,w)]
        ma,mb=avg(a),avg(b)
        var_a=sum(dot(sub(x,ma),sub(x,ma)) for x in a)/len(a)
        var_b=sum(dot(sub(x,mb),sub(x,mb)) for x in b)/len(b)
        joint=sum(dot(sub(x,y),sub(x,y)) for x,y in product(a,b))/(len(a)*len(b))
        assert joint==dot(sub(ma,mb),sub(ma,mb))+var_a+var_b
        nind+=1

# Negative control: same marginal rotation at both sites but perfectly
# correlated; PSD difference energy vanishes despite positive variance.
O=orb(F(3,5),F(4,5)); v=vectors[0]
a=[ad(inv(q),v) for q in O]
assert sum(dot(sub(x,x),sub(x,x)) for x in a)==0
assert sum(dot(sub(x,avg(a)),sub(x,avg(a))) for x in a)>0

# Three-site line orbit score with fixed center g1; independent ends.
gs=orb(F(3,5),F(4,5))
V0=quat(F(5,13),F(12,13),0,0); V1=quat(F(5,13),0,F(12,13),0)
P0=quat(F(3,5),0,0,F(4,5)); P1=quat(F(3,5),0,F(4,5),0)
def score(g0,g1,g2):
    return mul(mul(mul(V0,g1),inv(P0)),inv(g0))[0]+mul(mul(mul(V1,g2),inv(P1)),inv(g1))[0]
for g0,g1,g2 in product(gs,repeat=3):
    I=quat(1,0,0,0)
    assert score(g0,g1,g2)+score(I,g1,I)==score(g0,g1,I)+score(I,g1,g2)
    nlog+=1
print(f"PASS exact adjoint trace {nrad}, variance {nvar}, independent PSD decomposition {nind}, orbit score separations {nlog}; correlated negative")

"""Independent R124 exclusive-grade and even-source conditional algebra checks."""
from itertools import product,combinations
from random import Random
from fractions import Fraction as F
from math import prod
rng=Random(1241)
# Arbitrary (even nonmonotone) truth functions on mutually exclusive grades.
G=range(4);n=4
grade_states=list(product(G,repeat=n));zero=(0,)*n
def subsets(I):
    return [h for k in range(len(I)+1) for h in combinations(I,k)]
def restriction(g,I):return tuple(g[i] if i in I else 0 for i in range(len(g)))
def coeff(f,g,I):
    return sum((-1)**(len(I)-len(J))*f[restriction(g,J)] for J in subsets(I))
ctr=0
for case in range(14):
    f={g:rng.randrange(2) for g in grade_states};f[zero]=0
    for a in grade_states:
        active=tuple(i for i in range(n) if a[i])
        s=0
        for I in subsets(active):
            c=coeff(f,a,I)
            if c:assert any(f[restriction(a,J)] for J in subsets(I))
            assert abs(c)<=2**len(I)
            s+=c; ctr+=1
        assert s==f[a]
print("PASS",ctr,"exact arbitrary-chart graded Mobius contributions")
# Moving max-sum on two clocks with overlapping bounded templates, positive floor and saturation:
# test grade encoding, charge of potentially active locations by visits, and witness preservation.
# Each edge belongs to at most two templates per clock.
Hs=[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5)];floor=3;U=7;h=7
D=max(sum(e in H for H in Hs) for e in range(6));assert D==2
def tag(x):return 0 if x<floor else min(U,x)
def f(a):return int(max(a[:3])>=floor and max(a[3:])>=floor and max(a[:3])+max(a[3:])>=h)
for _ in range(5000):
    visits=[rng.randrange(12) for i in range(6)]
    spins=[rng.randrange(v+1) for v in visits]
    totals=[sum(spins[e] for e in H) for H in Hs]
    a=list(map(tag,totals))
    assert f(a)==f(totals)
    p=sum(sum(visits[e] for e in H)>=floor for H in Hs)
    assert p*floor<=D*sum(visits)
    for I in subsets(tuple(i for i in range(6) if a[i])):
        c=sum((-1)**(len(I)-len(J))*f(restriction(a,J)) for J in subsets(I))
        if c:
            assert any(i<3<=j and a[i]+a[j]>=h for i in I for j in I)
            assert len(I)*floor<=D*sum(visits)
print("PASS 5000 moving saturated max-sum/overlapping-template fixtures")
# Separately demonstrate the exact even nilpotent algebra of the normalized joint
# innovation from distinct chosen link sets. Variables below are degree-two
# commuting square-zero products of a toy Grassmann algebra.
z=(F(0),)*8
one=(F(1),)+z[1:]
def add(a,b):return tuple(u+v for u,v in zip(a,b))
def sc(c,a):return tuple(c*v for v in a)
def sub(a,b):return add(a,sc(-1,b))
def mul(a,b):
    out=[F(0)]*8
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            if i&j==0:out[i|j]+=u*v
    return tuple(out)
def gen(i):return tuple(F(j==1<<i) for j in range(8))
def expnil(a):
    assert not a[0]
    p=one;s=one
    for k in range(1,4):
        p=sc(F(1,k),mul(p,a));s=add(s,p)
    return s
def inv(a):
    assert a[0]==1
    b=sub(one,a);p=one;s=one
    for _ in range(3):p=mul(p,b);s=add(s,p)
    assert mul(s,a)==one;return s
L=4
states=list(product((-1,1),repeat=L))
# Gauge scalar pair interactions; all strictly positive. Nilpotent per-link hopping
# terms share Grassmann generators across links, including across the selected sets.
def w(g):return prod(F(5+g[i]*g[(i+1)%L],4) for i in range(L))
def H_i(g,i):return add(sc(F(g[i],3),gen(i%3)),sc(F(g[i],5),gen((i+1)%3)))
def H(g,I):
    s=z
    for i in I:s=add(s,H_i(g,i))
    return s
def O(g,I):
    return sc(F(sum(g[i] for i in I),2),add(gen(0),sc(F(1,4),gen(2))))
def getrow(g,I):
    cand=[q for q in states if all(q[i]==g[i] for i in range(L) if i not in I)]
    den=sum(w(q) for q in cand)
    body=z; num=z
    for q in cand:
        c=sc(w(q)/den,expnil(H(q,I)))
        body=add(body,c);num=add(num,mul(c,O(q,I)))
    return mul(inv(body),num)
def moment(Fn):
    out=z
    for g in states:
        v=mul(expnil(H(g,range(L))),Fn(g))
        out=add(out,sc(w(g),v))
    return out
def Dm(g,I):return sub(O(g,I),getrow(g,I))
for I in combinations(range(L),2):
    assert moment(lambda g:Dm(g,I))==z
    # Arbitrary raw insertion on others: even polynomial touches every
    # Grassmann block but no selected gauge variable.
    J=tuple(i for i in range(L) if i not in I)
    assert moment(lambda g:mul(Dm(g,I),O(g,J)))==z
    # Exact conditional cancellation for each fixed real exterior choice,
    # before any further integration or signed linear functional.
    for ext in product((-1,1),repeat=len(J)):
        cand=[g for g in states if tuple(g[j] for j in J)==ext]
        residual=z
        for g in cand:residual=add(residual,sc(w(g),mul(expnil(H(g,I)),Dm(g,I))))
        assert residual==z
    # A genuine overlap partner is allowed to have a nonzero contact.
    assert moment(lambda g:mul(Dm(g,I),O(g,I)))!=z
print("PASS joint body-one Grassmann conditional innovation, disjoint gauge supports vs actual overlap")

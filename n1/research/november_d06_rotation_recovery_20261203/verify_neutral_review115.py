#!/usr/bin/env python3
"""Independent exact compact-Haar/Grassmann R115 checks (finite algebra; not SYM proof)."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod
from functools import lru_cache

Z=(0,0,0,0)
ONE={Z:Q(1)}
def add(*polys):
    v={}
    for p in polys:
        for k,a in p.items(): v[k]=v.get(k,0)+a
    return {k:a for k,a in v.items() if a}
def sc(p,a): return {k:a*b for k,b in p.items() if a*b}
def mul(p,q):
    v={}
    for a,b in p.items():
        for c,d in q.items():
            e=tuple(x+y for x,y in zip(a,c)); v[e]=v.get(e,0)+b*d
    return {k:a for k,a in v.items() if a}
def dp(p,i):
    return {tuple(x-(j==i) for j,x in enumerate(k)):a*k[i] for k,a in p.items() if k[i]}
q=[{tuple(int(i==j) for j in range(4)):Q(1)} for i in range(4)]
# Left quaternion multiplication infinitesimal generator, T=(imaginary unit)/2.
def levi(i,j,k): return 0 if len({i,j,k})<3 else (1 if (i,j,k) in ((0,1,2),(1,2,0),(2,0,1)) else -1)
def X(p,i):
    v=[sc(q[i+1],Q(-1,2))]
    for a in range(3):
        v.append(add(sc(q[0],Q(int(i==a),2)),*(sc(q[b+1],Q(levi(i,b,a),2)) for b in range(3))))
    return add(*(mul(dp(p,k),v[k]) for k in range(4)))
# Homogeneous quaternion adjoint; no coordinate chart nor division by the field.
R=[]
for a in range(3):
    row=[]
    for b in range(3):
        s=add(sc(mul(q[0],q[0]),int(a==b)),*(sc(mul(q[j+1],q[j+1]),-int(a==b)) for j in range(3)),sc(mul(q[a+1],q[b+1]),2),*(sc(mul(q[0],q[j+1]),2*levi(j,b,a)) for j in range(3)))
        assert add(s,sc(add(*(X(X(s,j),j) for j in range(3))),Q(1,2)))=={}
        row.append(s)
    R.append(row)
# Exact Haar on S^3: even moments are products of (2a-1)!! / (4*6*...)
@lru_cache(None)
def haar_mon(e):
    if any(x%2 for x in e): return Q(0)
    k=sum(e)//2
    return Q(prod(prod(range(1,x,2)) for x in e),prod(range(4,4+2*k,2)))
def haar(p): return sum((a*haar_mon(k) for k,a in p.items()),Q(0))
# Grassmann coefficients in polynomial q. Two disjoint rank-two spin rows,
# matching the endpoint rank of Wilson forward/backward Majorana hopping.
def ga(*ps):
    d={}
    for p in ps:
        for k,a in p.items(): d[k]=add(d.get(k,{}),a)
    return {k:a for k,a in d.items() if a}
def gs(p,a): return {k:sc(b,a) for k,b in p.items() if sc(b,a)}
def gp(p,a): return {k:mul(b,a) for k,b in p.items() if mul(b,a)}
def gx(p,j): return {k:X(a,j) for k,a in p.items() if X(a,j)}
def gm(p,q,degree):
    d={}
    for i,a in p.items():
        for j,b in q.items():
            if i&j or (i|j).bit_count()>degree: continue
            # number of swaps of an occupied factor of p past one of q.
            odd=sum((j&((1<<n)-1)).bit_count() for n in range(i.bit_length()) if (i>>n)&1)%2
            k=i|j; d[k]=add(d.get(k,{}),sc(mul(a,b),(-1)**odd))
    return {k:a for k,a in d.items() if a}
# Six x generators then six y. Use degree four truncation: includes exact quartic jet.
B={(1<<(3*s+i))|(1<<(6+3*s+j)):R[i][j] for s,i,j in product(range(2),range(3),range(3))}
J=[gx(B,j) for j in range(3)]
assert ga(gs(B,2),*(gx(J[j],j) for j in range(3)))=={}
B2=gm(B,B,4)
expB=ga({0:ONE},gs(B,-1),gs(B2,Q(1,2)))
# Noncentral frozen staple and scalar gauge polynomial spectator, chosen so omitted
# derivative yields real nonzero coefficients. β coefficient through fourth order.
L=add(q[0],sc(q[1],Q(2,3)),sc(q[2],Q(-3,5)))
base=ga(gs(B,2),*(gm(j,j,4) for j in J))
lin=ga(*(gp(J[j],sc(X(L,j),-1)) for j in range(3)))
Bprime={0:add(q[0],mul(q[1],q[2]),sc(q[3],Q(1,4)))}
Bspec=ga({0:ONE},Bprime,gs(B,Q(1,3)))
spectators=[{0:ONE}, Bprime, Bspec]
checks=missing=quartic=0
for O in spectators:
    contact=ga(*(gm(J[j],gx(O,j),4) for j in range(3)))
    g0=gm(ga(gm(base,O,4),gs(contact,-1)),expB,4)
    g1=gm(gm(lin,O,4),expB,4)
    cfix=gm(contact,expB,4)
    omitq=gm(gm(ga(*(gm(j,j,4) for j in J)),O,4),expB,4)
    Lpow=ONE; prev={}
    for n in range(5):
        coeff=ga(gp(g0,sc(Lpow,Q(1,factorial(n)))),gp(g1,sc(prev,Q(1,factorial(n-1))) if n else {}))
        assert all(haar(p)==0 for p in coeff.values()),(n,[(k,haar(p)) for k,p in coeff.items() if haar(p)])
        checks+=len(coeff)
        missing+=sum(haar(mul(p,Lpow))!=0 for p in cfix.values())
        quartic+=sum(haar(mul(p,Lpow))!=0 for p in omitq.values())
        prev=Lpow; Lpow=mul(Lpow,L)
assert missing>0 and quartic>0
# Genuine 12 site modes plus two external modes: local Berezin top coefficient
# with mixed boundary pairing. E_x counts only the site modes.
D=14
S={(1<<i)|(1<<(i+1)):{Z:Q(i+3,7)} for i in range(0,14,2)}
S[(1<<0)|(1<<12)]={Z:Q(2,3)}; S[(1<<1)|(1<<13)]={Z:Q(3,11)}
SX={k:sc(p,Q((k&((1<<12)-1)).bit_count(),2)) for k,p in S.items()}
E=ga(SX,{0:{Z:Q(-6)}})
gexp={0:ONE}; gpwr={0:ONE}
for k in range(1,8):
    gpwr=gm(gpwr,S,D); gexp=ga(gexp,gs(gpwr,Q(1,factorial(k))))
scalecheck=scalecontact=0
for mask in [0,3,12,15, (1<<12)|(1<<13), (1<<0)|(1<<12), (1<<1)|(1<<13), (1<<0)|(1<<12)|(1<<1)|(1<<13)]:
    O={mask:ONE}; d=(mask&4095).bit_count()
    lhs=gm(gm(E,O,D),gexp,D).get((1<<D)-1,{}).get(Z,0)
    rhs=Q(-d,2)*gm(O,gexp,D).get((1<<D)-1,{}).get(Z,0)
    assert lhs==rhs
    scalecheck+=1; scalecontact+=bool(lhs)
assert scalecontact>0
# Injectivity scope: a positive spectrum forces each zero norm entry to vanish; a
# zero eigenvalue allows invisible nonzero entries, which is why β>0 is needed.
p1=[Q(2),Q(3),Q(5)]; p0=[Q(0),Q(3),Q(5)]
A=[[Q(int(i==0 and j==1)) for j in range(3)] for i in range(3)]
def sewn(p): return sum(p[i]**3*p[j]**2*A[j][i]**2 for i,j in product(range(3),repeat=2))
assert sewn(p1)>0 and sewn(p0)==0
# Explicit slab mask algebra with positive eigenvalues, integer L even so no radicals.
weights=0
for p_i,p_j,L,t,N in product([Q(1),Q(3,2),Q(2)],[Q(1),Q(1,3)], [2,4,6],[8,10], [32,40]):
    if min(t-L,N-t-L)<1: continue
    u=Q(7,9)/(p_i*p_j)**(L//2)
    assert p_i**N*(p_j/p_i)**t*u*u==p_i**(N-t-L)*p_j**(t-L)*Q(7,9)**2
    weights+=1
print(f'PASS: 9 exact adjoint Casimir polynomials; {checks} compact-Haar Grassmann Ward coefficients; {missing} omitted-contact and {quartic} omitted-quartic nonzero controls; {scalecheck} 12-site scaling checks ({scalecontact} nonzero contacts); {weights} slab-weight identities; 1 noninjective scope veto')

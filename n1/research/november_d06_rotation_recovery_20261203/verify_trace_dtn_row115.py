#!/usr/bin/env python3
"""Exact finite relative shift algebra and scalar-weight split; not a PDE proof."""
from fractions import Fraction as Q
from itertools import product
def add(a,b): return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
def scale(a,c): return tuple(tuple(c*x for x in r) for r in a)
def mul(a,b): return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def T(a): return tuple(zip(*a))
def inv(a):
    d=a[0][0]*a[1][1]-a[0][1]*a[1][0]; assert d
    return scale(((a[1][1],-a[0][1]),(-a[1][0],a[0][0])),1/d)
def mv(a,v): return tuple(sum(x*y for x,y in zip(row,v)) for row in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def vscale(v,r): return tuple(r*x for x in v)
def at(p,e,s): return tuple((x+s)%3 if i==e else x for i,x in enumerate(p))
P=list(product(range(3),repeat=2))
fac={p:Q(2+p[0])*Q(5-p[1],3) for p in P}
Jf={p:((Q(10+p[0],10),Q(1+p[1],7)),(Q(p[0]-p[1],13),Q(8+p[1],8))) for p in P}
J={p:scale(Jf[p],fac[p]) for p in P}
vec={p:(Q(2+p[0]*p[1],5),Q(p[1]-2*p[0],7)) for p in P}
def rel(p,e,s,minus):
    q=at(p,e,s)
    if minus: return mul(T(J[p]),T(inv(J[q])))
    return mul(inv(J[p]),J[q])
def relf(p,e,s,minus):
    q=at(p,e,s)
    if minus: return mul(T(Jf[p]),T(inv(Jf[q])))
    return mul(inv(Jf[p]),Jf[q])
def ratio(p,e,s,minus):
    q=at(p,e,s)
    r=fac[q]/fac[p]
    return 1/r if minus else r
def W(p,s,t):
    E=relf(p,0,s,False); H=relf(p,1,t,True)
    Hp=relf(at(p,0,s),1,t,True); Ep=relf(at(p,1,t),0,s,False)
    direct=add(mul(E,Hp),scale(mul(H,Ep),-1))
    expansion=add(add(mul(E,add(Hp,scale(H,-1))),add(mul(E,H),scale(mul(H,E),-1))), scale(mul(H,add(Ep,scale(E,-1))),-1))
    assert direct==expansion
    return direct
count=nonzero=split=wrong=0
for s,t in product(range(-1,2),repeat=2):
    total=Q(0); bridged=Q(0); wrongsplit=Q(0)
    for p in P:
        ps=at(p,0,s); pt=at(p,1,t); pst=at(ps,1,t)
        raw=add(mul(rel(p,0,s,False),rel(ps,1,t,True)),
                scale(mul(rel(p,1,t,True),rel(pt,0,s,False)),-1))
        a=ratio(p,0,s,False); d=ratio(p,1,t,True)
        assert a==ratio(pt,0,s,False) and d==ratio(ps,1,t,True)
        factor=scale(W(p,s,t),a*d)
        assert raw==factor
        total+=dot(vec[p],mv(raw,vec[pst]))
        # Change variable V=U^s, split relative scalar factors to opposite vectors.
        q=at(p,0,-s)
        left=vscale(vec[q],ratio(q,0,s,False))
        right=vscale(vec[at(p,1,t)],ratio(p,1,t,True))
        bridged+=dot(left,mv(W(q,s,t),right))
        wrongsplit+=dot(vscale(vec[q],ratio(p,0,s,False)),mv(W(q,s,t),right))
        count+=1
        nonzero+=any(x for row in raw for x in row)
    assert bridged==total
    if not s or not t: assert total==0
    else: split+=1; wrong+=bridged!=wrongsplit
assert nonzero>0 and wrong>0
print(f"PASS {count} exact relative commutator factorizations ({nonzero} nonzero), {split} nontrivial shifted scalar inner products, {wrong} wrong-shift weight vetoes")
# Paired even null: centered finite polynomials in both angles.
sym=0
for a,b in product(range(1,9),repeat=2):
    for s,t in product([Q(1,8),Q(2,7),Q(1,3)],repeat=2):
        f=lambda x,y:x**a*y**b
        sm=sum(f(x*s,y*t) for x,y in product([-1,1],repeat=2))/4
        assert sm==(s**a*t**b if a%2==b%2==0 else 0)
        assert abs(sm)<=s*s*t*t
        sym+=1
print(f"PASS {sym} independent paired small-angle polynomial cancellations")

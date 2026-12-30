"""Exact finite checks of the original two-line projected-moment transfer.
Discrete translation algebra is tested before any periodic reduction;
summation by parts uses noncommuting matrix coefficients. Numerical
checks are supplementary and not a proof of the native endpoint bounds.
"""
from itertools import product
from collections import Counter
import random

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def unit(d,i): return tuple(int(j==i) for j in range(d))
def norm(a): return sum(map(abs,a))
def path(z):
    d=len(z); p=(0,)*d; steps=[]
    for i,x in enumerate(z):
        e=unit(d,i)
        for _ in range(abs(x)):
            if x>0:
                steps.append((1,i,p));p=add(p,e)
            elif x<0:
                p=add(p,neg(e));steps.append((-1,i,p))
    assert p==z
    return steps
def clean(c): return {k:v for k,v in c.items() if v}

taylor_cases=0
for z in product(range(-3,4), repeat=4):
    d=len(z);zero=(0,)*d
    exact=Counter();exact[z]+=1;exact[zero]-=1
    for i,zi in enumerate(z):
        exact[unit(d,i)]-=zi;exact[zero]+=zi
    expanded=Counter(); count=0
    for s,i,a in path(z):
        for t,j,b in path(a):
            u=b
            # T_a-1 = sum t T_b Delta_j
            # residual sum s*t*T_b*Delta_j*Delta_i.
            expanded[add(add(u,unit(d,i)),unit(d,j))]+=s*t
            expanded[add(u,unit(d,i))]-=s*t
            expanded[add(u,unit(d,j))]-=s*t
            expanded[u]+=s*t
            count+=1
            assert norm(u)<=2*norm(z)+2
    assert clean(exact)==clean(expanded)
    assert count<=norm(z)**2
    taylor_cases+=1

# Exact noncommuting 2x2 matrix summation by parts on periodic lattice.
def m_add(a,b):return tuple(x+y for x,y in zip(a,b))
def m_neg(a):return tuple(-x for x in a)
def m_sub(a,b):return m_add(a,m_neg(b))
def m_adj(a):return (a[0],a[2],a[1],a[3])
def m_mul(a,b):return (a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3])
def m_prod(a,b,c):return m_mul(m_mul(a,b),c)
N=4;sites=list(product(range(N),repeat=2));rng=random.Random(42)
mat=lambda:tuple(rng.randrange(-7,8) for _ in range(4))
P={x:mat() for x in sites};H={x:mat() for x in sites};J=mat()
period=lambda x:tuple(a%N for a in x)
def shift(x,u):return period(add(x,u))
def diff(A,x,i):return m_sub(A[shift(x,unit(2,i))],A[x])
parts_cases=0
for i,j in product(range(2),repeat=2):
    e=unit(2,i)
    DH={x:diff(H,x,j) for x in sites}
    for u in product(range(-5,6),repeat=2):
        lhs=rhs=(0,0,0,0)
        for x in sites:
            lhs=m_add(lhs,m_prod(m_adj(P[x]),J,diff(DH,shift(x,u),i)))
            rhs=m_add(rhs,m_neg(m_prod(m_adj(diff(P,x,i)),J,DH[shift(x,add(u,e))])))
        assert lhs==rhs
        parts_cases+=1

# Actual centered parent, floor/ceil residue pieces and injectivity
# on each piece of fixed parent displacement. Exact in dimension 4.
cell_cases=0
for L in range(2,7):
    offsets=list(product(range(L),repeat=4));c=(L-1)//2
    for _ in range(20):
        u=tuple(rng.randrange(-20,21) for _ in range(4))
        pieces={}
        for r in offsets:
            x=tuple(a-c for a in r)
            d=tuple((a+b+c)//L for a,b in zip(x,u))
            shifted=tuple((a+b+c)%L for a,b in zip(x,u))
            assert all(q in {s//L,-((-s)//L)} for q,s in zip(d,u))
            seen=pieces.setdefault(d,set())
            assert shifted not in seen
            seen.add(shifted)
        assert len(pieces)<=16
        cell_cases+=1
print("Exact discrete Taylor expansion cases:",taylor_cases)
print("Noncommuting matrix summation-by-parts cases:",parts_cases)
print("Centered 4d cell-shift/count/injection cases:",cell_cases)
print("PASS; separate from actual mathematical native endpoint estimates.")

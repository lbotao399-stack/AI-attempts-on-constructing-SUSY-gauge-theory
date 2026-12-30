"""Finite exact checks for symmetric formal contact divergence and exterior torque.
No interacting estimate, positivity, cohomology theorem or continuum is tested.
"""
from fractions import Fraction as F
from itertools import product

n=4
zero=(0,)*n
def add(*terms):
    out={}
    for term in terms:
        for a,b in term.items(): out[a]=out.get(a,F(0))+b
    return {a:b for a,b in out.items() if b}
def scale(p,s): return {a:b*s for a,b in p.items() if b*s}
def d(p,i):
    out={}
    for a,b in p.items():
        if a[i]:
            b=b*a[i]; a=list(a); a[i]-=1; out[tuple(a)]=b
    return out
def x(p,i):
    out={}
    for a,b in p.items():
        a=list(a); a[i]+=1; out[tuple(a)]=b
    return out
def lap(p): return add(*(d(d(p,i),i) for i in range(n)))
def exponents(k):
    for a in product(range(k+1), repeat=n):
        if sum(a)==k: yield a
def inverse(v,k):
    dot=add(*(x(v[i],i) for i in range(n)))
    return [[add(scale(add(d(v[j],i),d(v[i],j)), F(1,k-1)),
                 scale(d(d(dot,i),j),-F(1,k*(k-1)))) for j in range(n)] for i in range(n)]
count=0
for degree in range(2,8):
    for a in exponents(degree):
        for c in range(n):
            v=[{} for _ in range(n)];v[c]={a:F(1)}
            S=inverse(v,degree)
            assert all(S[i][j]==S[j][i] for i in range(n) for j in range(n))
            assert all(add(*(x(S[i][j],i) for i in range(n)))==v[j] for j in range(n))
            count+=1
# Leibniz: Δ(ξν ∂μ f)=ξν ∂μ Δf+2(∂λ ξν) ∂μ∂λ f
# ξ = x_r e_s-x_s e_r, and choices where ξν=0 are included.
torque_checks=0
for degree in range(1,6):
    for a in exponents(degree):
        f={a:F(1)}
        for r in range(n):
            for s in range(r+1,n):
                for nu in range(n):
                    pieces=[(r,1)] if nu==s else [(s,-1)] if nu==r else []
                    for mu in range(n):
                        lhs=lap(add(*(scale(x(d(f,mu),i),sgn) for i,sgn in pieces)))
                        rhs=add(*(scale(x(d(lap(f),mu),i),sgn) for i,sgn in pieces),
                                *(scale(d(d(f,mu),i),2*sgn) for i,sgn in pieces))
                        assert lhs==rhs
                        torque_checks+=1
# Test that the omission of the Hessian correction is detected, not vacuous.
v=[{(2,0,0,0):F(1)}, {}, {}, {}]; k=2
bad=[[scale(add(d(v[j],i),d(v[i],j)),F(1,k-1)) for j in range(n)] for i in range(n)]
assert any(add(*(x(bad[i][j],i) for i in range(n)))!=v[j] for j in range(n))
print(f"PASS symmetric inverse {count}, torque Leibniz {torque_checks}, Hessian omission rejected")

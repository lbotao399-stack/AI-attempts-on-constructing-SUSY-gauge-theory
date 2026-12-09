"""Exact finite polynomial tests of original electric Casimir identities, not an ensemble proof."""
from fractions import Fraction as F
from math import prod, factorial

def add(*ps):
    r={}
    for p in ps:
        for k,v in p.items(): r[k]=r.get(k,0)+v
    return {k:x for k,x in r.items() if x}
def sc(p,c): return add({k:c*v for k,v in p.items()})
def mul(p,q):
    r={}
    for i,x in p.items():
        for j,y in q.items(): r[i+j]=r.get(i+j,0)+x*y
    return add(r)
def der(p): return {k-1:v*k for k,v in p.items() if k>0}
def compose(p,q):
    out={}; qpow={0:F(1)}
    for i in range(max(p,default=0)+1):
        out=add(out,sc(qpow,p.get(i,0))); qpow=mul(qpow,q)
    return out
def op_neg_l(p): return sc(add(mul({0:1,2:-1},der(der(p))),mul({1:-3},der(p))),F(-1,4))
def qratio_t(p,b): # q^-1(-L/beta)(q p) directly in t
    qd=add(der(p),sc(p,b))
    qdd=add(der(qd),sc(qd,b))
    return sc(add(mul({0:1,2:-1},qdd),mul({1:-3},qd)),-1/(4*b))
def T(p,v):
    return sc(add(mul({1:2,2:-v},add(der(der(p)),sc(der(p),-2),p)),
                  mul({0:3,1:-3*v},add(der(p),sc(p,-1)))),F(-1,4))
def chi(n):
    a={}; b={0:F(1)}
    for _ in range(n): a,b=b,add(mul({1:2},b),sc(a,-1))
    return b
def df(n): return prod(range(1,n+1,2))
ct1=ct2=ct3=ct4=ct5=0
for n in range(97):
    U=chi(n)
    assert op_neg_l(U)==sc(U,F(n*(n+2),4))
    ct1+=1
for b in [F(i,j) for i in range(1,10) for j in range(1,7)]:
    fy={0:F(1)}; ft={0:F(1)}; subs={0:1,1:-1/b}
    for k in range(9):
        assert compose(ft,subs)==fy
        fy=T(fy,1/b); ft=qratio_t(ft,b); ct2+=1
y0={0:F(1)}
for k in range(19):
    # y = (chi^2_3)/4, R^2 = (chi^2_3)/8.
    assert sum(v*F(df(2*i+1),4**i) for i,v in y0.items())==F(df(2*k+1),8**k)
    y0=T(y0,0); ct3+=1
# Multiplicative thermal Casimir covariance from Wick tested on three-color two-face PSD 4P.
for p in range(1,17):
    for q in range(1,17):
        for d in range(-8,9):
            u,v,c=F(p,18),F(q,18),F(d,18)
            if c*c>min(u*v,(1-u)*(1-v)): continue
            mx,my=3*u/2,3*v/2
            mxy=mx*my+F(3,2)*c*c
            a,b=3*(1-u)/4,3*(1-v)/4
            cross=F(9,16)-F(3,8)*(mx+my)+mxy/4
            assert cross-a*b==F(3,8)*c*c
            ct4+=1
# Translation of weighted spin multiplicity into sphere-integral L(z R)/L(z/2):
# compare coefficients in M_n(z)*L(z/2)=L((n+1)z/2); here n is twice spin.
for n in range(83):
    moms=[sum(F(m**(2*k),2**(2*k)) for m in range(-n,n+1,2))/(n+1)
          for k in range(10)]
    for k in range(10):
        lhs=sum(moms[t]/factorial(2*t)*F(1,4**(k-t)*factorial(2*(k-t)+1)) for t in range(k+1))
        rhs=F((n+1)**(2*k),4**k*factorial(2*k+1))
        assert lhs==rhs
        ct5+=1
print(f'PASS: {ct1} Chebyshev Casimir eigenpolynomials, {ct2} finite-beta radial conjugacies, {ct3} limiting moments, {ct4} joint Wick identities, {ct5} finite spin/spherical MGFs (rational arithmetic).')

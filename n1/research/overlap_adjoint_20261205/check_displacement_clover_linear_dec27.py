"""Exact midpoint Fourier check: raw clover displacement minus unit central derivative.
Flat linearized symbol only; no interacting normalized source claim.
"""
import itertools as it
import sympy as S
s=S.symbols('s0:4'); c=S.symbols('c0:4'); A=S.symbols('A0:4')
d=[s[i]*c[i] for i in range(4)]
def f(mu,rho):return c[mu]*c[rho]*(s[mu]*A[rho]-s[rho]*A[mu])
def normal(e):
    return S.expand(e).subs({c[i]**2:1+s[i]**2/4 for i in range(4)}, simultaneous=True).expand()
count=0
for nu,mu,rho in it.product(range(4),repeat=3):
    if mu==rho:continue
    # exact weighted plaquette/link tangent and clover difference at plateau
    delta=lambda j:c[j]*f(nu,j)
    df=c[mu]*c[rho]*(s[mu]*delta(rho)-s[rho]*delta(mu))
    bianchi=d[mu]*f(nu,rho)-d[rho]*f(nu,mu)-d[nu]*f(mu,rho)
    assert S.expand(bianchi)==0
    rhs=(d[mu]*s[rho]**2*f(nu,rho)-d[rho]*s[mu]**2*f(nu,mu))/4
    # reduce c_j^2 using s_j^2=4(c_j^2-1); factor before substitution
    expr=S.expand(df-d[nu]*f(mu,rho)-rhs)
    for i in range(4):
        expr=S.rem(expr,c[i]**2-1-s[i]**2/4,c[i])
    assert S.expand(expr)==0,(nu,mu,rho,expr)
    count+=1
print("PASS",count,"axis selections × exact Bianchi and displacement residual identity")

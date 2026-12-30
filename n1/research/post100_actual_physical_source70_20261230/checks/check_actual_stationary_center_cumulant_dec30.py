"""Exact rational Gaussian two-cumulant fixture for stationary-centered degree-two cancellation."""
from functools import lru_cache
from itertools import product
from fractions import Fraction as F
from random import Random
import sympy as sp

g,S=sp.symbols('g S')
rng=Random(12104)

for trial in range(16):
    dim=2 if trial<12 else 3
    z=sp.symbols('z:'+str(dim));
    B=sp.Matrix(dim,dim,lambda i,j:rng.randint(-2,2)); C=B*B.T+sp.eye(dim); Ci=C.inv()
    mu=sp.Matrix([g**2*S**2*rng.randint(-3,3) for i in range(dim)])
    L=sp.Matrix([rng.randint(-3,3) for i in range(dim)]);
    D=sp.Matrix(dim,dim,lambda i,j:rng.randint(-3,3)); L2=D+D.T
    H=sp.Matrix(dim,dim,lambda i,j:rng.randint(-3,3)); R2=g*S*(H+H.T)
    zz=sp.Matrix(z)
    T=sp.expand(sum(rng.randint(-2,2)*z[i]*z[j]*z[k] for i,j,k in product(range(dim),repeat=3)))
    W=sp.expand((L.T*zz)[0]+(zz.T*L2*zz)[0]/2+sum(rng.randint(-2,2)*x**3 for x in z))
    R=sp.expand((mu.T*Ci*zz)[0]+(zz.T*R2*zz)[0]/2+T+sum(rng.randint(-2,2)*x**4 for x in z))
    # gaussian ξ covariance g² C, ζ=μ+ξ
    @lru_cache(None)
    def moment(alpha):
        if not any(alpha): return sp.Integer(1)
        i=next(i for i,a in enumerate(alpha) if a); beta=list(alpha); beta[i]-=1
        out=mu[i]*moment(tuple(beta))
        for j,b in enumerate(beta):
            if b:
                delta=beta.copy(); delta[j]-=1
                out+=b*g*g*C[i,j]*moment(tuple(delta))
        return sp.expand(out)
    def E(p):
        return sp.expand(sum(coef*moment(alpha) for alpha,coef in sp.Poly(p,*z).terms()))
    def cov(a,b): return sp.expand(E(a*b)-E(a)*E(b))
    result=sp.expand(E(W)-cov(W,R)/g**2+cov(W,W)/2)
    r3tr=sp.Matrix([sum(sp.diff(T,z[i],z[j],z[k])*C[j,k] for j,k in product(range(dim),repeat=2)) for i in range(dim)])
    target=g*g*(sp.trace(L2*C)+(L.T*C*L)[0]-(L.T*C*r3tr)[0])/2
    diff=sp.expand(result-target)
    assert all(diff.coeff(g,k)==0 for k in range(3)), (trial,diff)
print('PASS exact stationary-centered selected Gaussian cumulant fixtures', trial+1)

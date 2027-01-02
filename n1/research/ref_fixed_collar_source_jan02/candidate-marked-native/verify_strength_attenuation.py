"""Numerical radial asymptotic; exact central commuting mean product sanity check."""
import mpmath as mp
import sympy as S
from itertools import product
mp.mp.dps=45
checks=0
for t in map(mp.mpf,['0.1','1','10','100','1000','10000']):
    # Rescaled u=t r avoids large-t quadrature underflow.
    cuts=sorted(set([mp.mpf(0),min(2*t,1),min(2*t,10),min(2*t,50),2*t]))
    def I(p):return mp.quad(lambda u:mp.exp(-u)*u**p*mp.sqrt(max(0,2-u/t)),cuts)
    tr=I(mp.mpf('1.5'))/I(mp.mpf('.5')); m=1-tr/t
    assert 0<m<1 and tr<=mp.mpf('1.5');checks+=2
    if t>=1000:
        assert abs(tr-mp.mpf('1.5'))<=2/t;checks+=1
        assert abs(t*(-mp.log(m**4))-6)<=10/t;checks+=1
# Exact 4 independent bond check for a discrete central first moment.
# This is NOT the native Haar distribution, only the algebraic factorization.
I=S.I;g=[S.eye(2),-S.eye(2),S.diag(I,-I),S.diag(-I,I)]
p=[S.Rational(1,2),S.Rational(1,6),S.Rational(1,6),S.Rational(1,6)]
m=S.Rational(1,3)
assert sum((u*q for u,q in zip(g,p)),S.zeros(2))==m*S.eye(2);checks+=1
Q=[S.Matrix([[0,1],[-1,0]]),S.diag(I,-I),S.Matrix([[0,I],[I,0]]),S.eye(2)]
for orient in [[1,1,-1,-1],[1,-1,1,-1],[-1,1,-1,1]]:
    ref=S.eye(2)
    for b,s in enumerate(orient):ref*=Q[b]**s
    avg=S.zeros(2)
    for ts in product(range(4),repeat=4):
        W=S.eye(2);wt=S.prod(p[v] for v in ts)
        for b,s in enumerate(orient):W*=(g[ts[b]]*Q[b])**s
        avg+=wt*W
    assert (avg-m**4*ref).applyfunc(S.simplify)==S.zeros(2);checks+=1
print(f'PASS {checks} high-precision radial asymptotic/moment and exact ordered independent bond checks.')

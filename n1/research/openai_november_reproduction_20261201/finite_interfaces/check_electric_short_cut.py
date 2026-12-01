"""Exact native electric frame ratio/form and derivative-on-cutoff checks."""
import sympy as S
from itertools import product
Q=S.Rational
# Finite noncommuting polar-frame bridge. Each label block shifts by one.
q=S.Matrix([[0,Q(1,4),0,0],[Q(1,4),0,Q(1,3),0],[0,Q(1,3),0,Q(1,4)],[0,0,Q(1,4),0]])
A=S.eye(4)+q/2
for beta in (4,8,16):
    for dims in ((1,2,3,4),(4,5,6,7),(14,15,16,17)):
        # Model exact rational square roots with ratios inside the
        # analytic Bessel bounds. The form argument only needs those bounds.
        bq=Q(beta)
        vals=[S.Integer(1)]
        for d in dims[:-1]:
            vals.append(vals[-1]*(bq+d)/(bq+2*d))
        k=S.diag(*vals)
        K=k*k
        for i,d in enumerate(dims[:-1]):
            assert (1+2*Q(d+1,beta))**-1 <= K[i+1,i+1]/K[i,i] <= 1
        L=k*A*k
        M=k.inv()*q*k
        B=k*A*q*k
        assert B==L*M
        assert S.trace(L**3*B)==S.trace(L**4*M)
        x=Q(2*(max(dims)+2),beta)
        for i in range(3):
            u=vals[i]/vals[i+1]
            assert 0<=(u+1/u)/2-1<=2*x*x
# Exact four-link extreme ratio inequality, all orientation combos.
cases=0
for x,sgn in product((Q(1,100),Q(1,4),Q(1),Q(3),Q(11)),product((-1,1),repeat=4)):
    u=(1+x)**Q(sum(sgn),2)
    assert 0<=(u+1/u)/2-1<=2*x*x
    cases+=1
# SU2 plaquette coordinate d derivatives: a fixed oriented root flow rotates
# scalar/vector by half-angle; reference U=(3+4 i sigma1)/5.
s=S.symbols('s',real=True)
d=1-(3*S.cos(s/2)-4*S.sin(s/2))/5
d0=d.subs(s,0)
assert S.diff(d,s).subs(s,0)**2 <= d0/2
assert abs(S.diff(d,s,2).subs(s,0))<=Q(1,4)
print("Exact electric frame cyclicity, ratio intervals and 80 four-link extremes; SU(2) derivative-on-cutoff bound passed.")

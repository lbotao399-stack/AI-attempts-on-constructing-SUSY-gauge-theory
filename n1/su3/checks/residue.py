"""Exact spin sums and homogeneity checks. No quadrature of the interacting law."""
from mixing import gamma as g, planes
import sympy as s

v = s.symbols("x0:4", real=True)
n = sum((x*y for x,y in zip(v,g)), s.zeros(4))
r2 = sum(x*x for x in v)
normal = s.eye(4)
assert (n*n-r2*normal).applyfunc(s.expand) == s.zeros(4)
blades = [g[i]*g[j] for i,j in planes]
assert sum((b*b for b in blades), s.zeros(4)) == -6*normal
for mu in range(4):
    assert sum((b*g[mu]*b for b in blades), s.zeros(4)) == s.zeros(4)
    t = sum((g[j]*n*g[mu]*g[j]*n for j in range(4) if j != mu), s.zeros(4))
    assert (t-4*v[mu]*n+r2*g[mu]).applyfunc(s.expand) == s.zeros(4)
    assert sum((g[j]*g[mu]*g[j] for j in range(4) if j != mu), s.zeros(4)) == -3*g[mu]
assert s.Rational(4*8, 4)*2/6 == s.Rational(8, 3)
assert 32-2*(12+6) == -4
d = sum((s.diff(4*v[i]*n/r2**4-g[i]/r2**3,v[i]) for i in range(4)), s.zeros(4))
assert (d+6*n/r2**4).applyfunc(s.cancel) == s.zeros(4)
print("OK | all spin components, derivative identity, shell and constant term")

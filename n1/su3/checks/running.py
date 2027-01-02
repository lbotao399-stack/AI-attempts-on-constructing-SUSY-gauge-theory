"""Exact octet traces and transverse angular numerators."""
import sympy as s

I = s.I
t = []
for i,j in [(0,1), (0,2), (1,2)]:
    e = s.zeros(3)
    e[i,j] = 1
    t.extend([(e + e.T)/2, I*(e.T - e)/2])
    if j == 1:
        t.append(s.diag(1,-1,0)/2)
t.append(s.diag(1,1,-2)/(2*s.sqrt(3)))
assert 2*s.trace(2*t[0]*t[0]*t[7]) == 1/s.sqrt(3)
ad = [s.Matrix(8,8,lambda i,j: 2*s.trace(t[i]*(-I)*(x*t[j]-t[j]*x))) for x in t]
for i in range(8):
    assert ad[i].T == -ad[i]
    for j in range(8):
        assert 2*s.trace(t[i]*t[j]) == int(i == j)
        assert s.trace(ad[i]*ad[j]) == -3*int(i == j)
assert ad[2][0,1] == -1
q,u,v = s.symbols("q u v")
def average(expression):
    a = s.expand(s.series(expression,q,0,3).removeO()).coeff(q,2)
    def moment(i,j):
        return s.rf(s.Rational(1,2),i//2)*s.rf(s.Rational(1,2),j//2)/s.rf(2,(i+j)//2)
    return sum(x*moment(i,j) for (i,j),x in s.Poly(a,u,v).terms() if i%2 == j%2 == 0)
orbital = average(-4*u**2/(1+2*q*v+q*q))
spinor = average(4*(2*u**2-1-q*v)/(1+2*q*v+q*q))
assert orbital == s.Rational(1,3) and spinor == s.Rational(4,3)
assert 3*(orbital - 4 + spinor/2) == -9
print("OK | eight adjoint generators, C_A=3, gauge+ghost=-11, Majorana=+2")

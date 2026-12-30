"""Symbolic checks for one magnetic Wilson plane.

Run python3 -I -B check_form.py with SymPy 1.14.0. No lattice discretization
is used. Coefficients are rational functions of the real half-angle tangent.
"""
from collections import defaultdict

import sympy as s

if s.__version__ != "1.14.0" or not __debug__:
    raise RuntimeError("Use SymPy 1.14.0 with assertions enabled")

t = s.Symbol("t", real=True)
i = s.I
q = (1-i*t)/(1+i*t)
a = 2*t
eps = 2*t**2/(1+t**2)
half = s.Rational(1, 2)
z = (0, 0, 0, 0)


class Word(dict):
    """Normal form U^r V^s gamma_x^b gamma_y^c. UV=qVU."""
    def __add__(self, other):
        out = defaultdict(int, self)
        for key, c in other.items():
            out[key] += c
        return Word(out)

    def __neg__(self):
        return self.scale(-1)

    def __sub__(self, other):
        return self + (-other)

    def scale(self, c):
        return Word({k: c*v for k, v in self.items()})

    def __mul__(self, other):
        out = defaultdict(int)
        for (r, h, b, c), m in self.items():
            for (u, v, d, e), n in other.items():
                out[r+u, h+v, b ^ d, c ^ e] += (-1)**(c*d)*q**(-h*u)*m*n
        return Word(out)

    def adj(self):
        return Word({(-r, -h, b, c): (-1)**(b*c)*q**(-r*h)*s.conjugate(m)
                     for (r, h, b, c), m in self.items()})

    def herm(self):
        return (self + self.adj()).scale(half)

    def sq(self):
        return self.adj()*self

    def same(self, other):
        return all(s.cancel(v) == 0 for v in (self-other).values())


one = Word({z: 1})
U, V, X, Y = [Word({tuple(int(k == j) for k in range(4)): 1}) for j in range(4)]
assert (U*V).same((V*U).scale(q))
assert not (U*V).same((V*U).scale(1/q))
assert (X*Y).same(-(Y*X))
assert (U*V*X*Y).adj().same(Y*X*V.adj()*U.adj())
C, D = U.herm(), V.herm()
S, T = [(g-g.adj()).scale(half/i) for g in (U, V)]
L, M = one-C, one-D
J = (X*Y).scale(i)
A, B = C+(X*S).scale(i), D-(Y*T).scale(i)
Q = A*J*B
for m in (U, V, X, Y, J, A, B, Q):
    assert m.sq().same(one)
assert (C*T-T*C).same((S*D).herm().scale(-i*a))
assert (S*D-D*S).same((C*T).herm().scale(-i*a))
assert (S*T-T*S).same((C*D).herm().scale(i*a))
E = (L+M-one+(X*S+Y*T).scale(i)).sq()-one
anti = L*M+M*L
P = (J*C*D+X*C*T-Y*S*D).herm()
assert E.same(anti+P.scale(a))
assert P.same(Q.herm()+(C*D).herm().scale(t))
assert not P.same(Q.herm()-(C*D).herm().scale(t))
assert not E.same(anti-P.scale(a))
F = U-one
assert anti.same((F.adj()*M*F+F*M*F.adj()).scale(half)-D.scale(eps))
A0, E0, F0 = one+Q, (A-one)*J, A*J*(B-one)
spin = one+Q.herm()-(one+J).scale(half)+(L+M).scale(2)
assert spin.same(((A0+E0+F0).sq()+(E0-F0).sq().scale(2)).scale(half**2))
assert (A.adj()*(Q+one)).same(C+J*D-(X*(S+T.scale(i))).scale(i))
print("Exact Weyl algebra: 8 unitaries, 3 commutators, Wilson square, anticommutator, spin squares")
print("Reversed phase, spin coefficient and tangent correction rejected")

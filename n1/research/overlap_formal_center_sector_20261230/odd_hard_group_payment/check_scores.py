"""Exact tests of a held discontinuous argument and six joint scores."""
import json
import sympy as s

x, u, v = s.symbols("x u v", real=True)
g = s.Rational(1, 3)
C = s.Matrix([[1+x**2, -x], [-x, 1]])
P = C.inv()
assert C.det() == 1 and P == s.Matrix([[1, x], [x, 1+x**2]])
# The full covariance appends an independent Gaussian plus coordinate 1.
A = s.Matrix([[1, 0, 0], [0, 1, 0], [1, 0, 1]])
full = A*s.diag(C, 1)*A.T
assert full[:2, :2] == C and full.inv()[:2, :2]-P == s.diag(1, 0)
# Reusing the same physical coordinate in a second frame is singular.
W = s.Matrix([[1, 0], [0, 1], [-1, 0]])
assert (W*C*W.T).det() == 0
# Hold one observed variable U = x+g Z_1 fixed. At x=0 undo the
# Jacobian once and return to u=U/g and the untouched v=Z_2.
z = s.Matrix([u-x/g, v])
log = -(z.T*P*z)[0]/2
score = s.Integer(1)


def half(k):
    return (2**s.Rational(k, 2)*s.gamma(s.Rational(k+1, 2)) /
            (2*s.sqrt(s.pi)))


def integral(poly):
    return s.simplify(sum(c*half(i)*2*half(j)
                          for (i, j), c in poly.terms() if j % 2 == 0))


if __name__ == "__main__":
    assert __debug__
    # Closed form for P(U>0). No differentiation of its indicator.
    cdf = (1+s.erf(x/(g*s.sqrt(2*(1+x**2)))))/2
    ser = cdf.series(x, 0, 7).removeO().expand()
    sig = []
    for k in range(7):
        poly = s.Poly(score.subs(x, 0), u, v)
        assert poly.total_degree() <= 2*k
        calc = integral(poly)
        assert s.simplify(calc-s.factorial(k)*ser.coeff(x, k)) == 0
        sig.append([poly.total_degree(), str(calc)])
        score = s.expand(s.diff(score, x)+score*s.diff(log, x))
    assert sig[1][1] != "0"
    print(json.dumps(dict(scores=sig, singular_repeat=True, joint_inverse=True),
                     sort_keys=True, separators=(",", ":")))

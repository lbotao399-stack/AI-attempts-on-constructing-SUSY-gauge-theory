"""Exact local guard identities, including a noncommuting SU(2) test.
Finite Taylor algebra verifies signs and orders, not analytic margins.
"""
import json
import sympy as s

ZERO, E = s.zeros(2), s.eye(2)
I = s.I
X = s.diag(I, -I)
Y = s.Matrix([[0, 1], [-1, 0]])
Z = X*Y
K = 6


def constant(a):
    return [a]+[ZERO]*K


def exp1(a):
    return [a**k/s.factorial(k) for k in range(K+1)]


def plus(a, b):
    return [x+y for x, y in zip(a, b)]


def scale(t, a):
    return [t*x for x in a]


def prod2(a, b):
    return [sum((a[i]*b[j-i] for i in range(j+1)), ZERO).applyfunc(s.expand)
            for j in range(K+1)]


def prod(a, *tail):
    for b in tail:
        a = prod2(a, b)
    return a


def star(a):
    return [x.H for x in a]


def lie(a):
    return scale(s.Rational(1, 2), plus(a, scale(-1, star(a))))


def check(a, b):
    assert len(a) == len(b) == K+1
    for x, y in zip(a, b):
        assert (x-y).applyfunc(s.expand) == ZERO


def nearlog(a):
    assert a[0] == E
    x = plus(a, constant(-E))
    total, power = constant(ZERO), constant(E)
    for j in range(1, K+1):
        power = prod(power, x)
        total = plus(total, scale(s.Rational((-1)**(j-1), j), power))
    return total


def reversal():
    # A predictor and a coarse link with distinct oriented adjoint actions.
    q = prod(exp1(Y), exp1(Z))
    u = prod(exp1(X), exp1(Y))
    check(prod(q, star(q)), constant(E))
    check(prod(u, star(u)), constant(E))
    tangent = constant(Y)
    # derivative of Q^{-1} in a left perturbation exp(sY)Q
    d_inverse = prod(star(q), scale(-1, tangent))
    back = prod(d_inverse, q)
    check(back, scale(-1, prod(star(q), tangent, q)))
    assert back[1] != scale(-1, prod(star(u), tangent, u))[1]
    noise = lie(prod(u, star(q)))
    check(lie(prod(star(u), q)), scale(-1, prod(star(u), noise, u)))
    # Central vertex change affects neither relative products nor adjoints.
    check(prod(scale(-1, u), scale(-1, star(q))), prod(u, star(q)))


def frame():
    tail, head, base, noise, copy = X+2*Y, Z-Y, X+Y-Z, Y+Z, X-Z
    for sign in (0, 1, -1):
        # Linear tree-slice row Atr = A0 + d phi. Copy is removed in a_l.
        row = base+head-tail
        v = prod(exp1(row-copy+sign*noise), exp1(copy))
        w = nearlog(prod(exp1(tail), v, exp1(-head)))
        assert w[0] == ZERO and w[1] == base+sign*noise
        assert w[2] != ZERO
        a = exp1(tail)
        check(nearlog(a), [ZERO, tail]+[ZERO]*(K-1))
    tree = nearlog(prod(exp1(tail), exp1(-head)))
    assert tree[1] == tail-head
    # A left residual rotation at the anchor is essential.
    f = lie(prod(exp1(X), exp1(Y), exp1(-X), exp1(-Y)))
    changed = prod(exp1(tail), f, exp1(-tail))
    assert changed[3] != f[3]
    check(prod(exp1(-tail), changed, exp1(tail)), f)


def margin():
    # Principal-compression inverse retains crossing Gram rows and the
    # exterior correction has plus sign. This is local matrix algebra.
    rows = s.Matrix([[1, 0, 0], [1, -1, 0], [0, 1, -1], [0, 0, 2]])
    a = rows.T*rows
    z = s.Matrix([1, 3, -1])
    j = s.Matrix([2, 5, 9])
    v, b = a[:2, :2].inv(), a[:2, 2:]
    lhs = -v*j[:2, :]-z[:2, :]
    residual = (a*z+j)[:2, :]
    assert lhs == -v*residual+v*b*z[2:, :]
    assert lhs != -v*residual-v*b*z[2:, :]
    assert v != (rows[:2, :2].T*rows[:2, :2]).inv()
    return [str(x) for x in lhs]


if __name__ == "__main__":
    assert __debug__
    reversal()
    frame()
    print(json.dumps(dict(order=K, oriented=True, tree=True, noise_signs=3,
                          crossing=margin()), sort_keys=True, separators=(",", ":")))

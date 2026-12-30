"""Exact axial alias group, principal pole and ordered graph update diagnostics."""
import json
from sympy import Matrix, Rational, QQ, eye, zeros

K = QQ.cyclotomic_field(36)
w = K.unit
I = w**9
assert I**2 == -K.one
L = 3


def avg(n, j):
    return sum((w**((k*j) % 36) for k in range(-(n//2), n//2+1)), K.zero)/K(n)


def band(n, j):
    assert 36 % n == j % n == 0 and j % 36
    def term(k):
        z = w**(k % 36)
        return avg(n, k)**8*(z+1)/(z-1)
    return sum((term((j+36*r)//n) for r in range(n)), K.zero)/K(n)


def mul(a, b):
    return [[sum((u*v for u, v in zip(row, col)), K.zero)
             for col in zip(*b)] for row in a]


def block(e, f, g, h):
    return [list(u)+list(v) for u, v in zip(e+g, f+h)]


def axial(n, alpha):
    # Coarse momentum pi/2. The transverse box factors vanish off this slice.
    idx = [3, 15, -9]
    t = [avg(L, j)**4 for j in idx]  # sqrt(L) t_l
    x = [band(n, j) for j in idx]
    assert all(band(n, -j) == -u for j, u in zip(idx, x))
    y = band(L*n, 9)
    terms = [a*a*b/K(L) for a, b in zip(t, x)]
    assert y == sum(terms, K.zero) and all(terms)
    z = terms[1]+terms[2]
    b = alpha**2
    d = K.one/(1-b*y*y)
    f = -y*d
    a = [[(b*f*u*v)/K(L) for v in t] for u in t]
    def tab(fn):
        return [[fn(i, j, K(int(i == j))) for j in range(L)] for i in range(L)]
    r = tab(lambda i, j, e: e-a[i][j]*x[j])
    s = tab(lambda i, j, e: x[i]*a[i][j])
    h = tab(lambda i, j, e: x[i]*r[i][j])
    m = block(r, a, h, s)
    assert t[0]**2*h[0][0]/K(L) == d*y-z+b*(y*f*z+z*f*y-z*f*z)
    assert mul(m, m) == m
    p = tab(lambda i, j, e: e/(1-x[i]**2))
    proj = block(p, tab(lambda i,j,e: -x[i]*p[i][j]),
                 tab(lambda i,j,e: x[i]*p[i][j]),
                 tab(lambda i,j,e: e-p[i][j]))
    assert mul(proj, m) == m and mul(m, proj) == proj
    return m


def noncommuting():
    y = Matrix([[3, -4], [2, 11]])
    z = Matrix([[0, 2], [-7, 3]])/11
    b = Rational(289, 256)
    d = (eye(2)+b*y*y.T).inv()
    f = y.T*d
    q = y-z
    r = q-b*q*f*q
    assert r == d*y-z+b*(y*f*z+z*f*y-z*f*z)
    assert r != y*d-z+b*(y*f*z+z*f*y-z*f*z)
    p = Matrix.diag(1, 1, 0, 0)
    m = p.copy()
    m[:2, 2:] = Matrix([[3, 1], [-2, 0]])
    c, e = zeros(4), zeros(4)
    c[2:, :2] = z/64
    e[2:, :2] = y/256
    assert m*m == m and p*m == m and m*p == p
    unit = eye(4)
    s = (unit+m*c).inv()
    t = (unit+m*e).inv()
    mc, me = (unit+c)*s*m, (unit+e)*t*m
    assert me-mc == (unit-me)*(e-c)*s*m
    assert me-mc != (unit-mc)*(e-c)*s*m
    assert mc*mc == mc and p*mc*(unit-p) == (unit-c)*mc*(unit+c)-p
    assert p*mc*(unit-p) != mc-p
    return str((me-mc)[0, 2])


def zero_fiber():
    # Scalar fine principal occupied minus, coarse complement plus.
    a = 1 + I/K(1000)
    root = w**3+w**(-3)
    assert root**2 == K(3)
    f, g = K(7), 2*I
    up, um, vp, vm = K.zero, root*g/a, root*f/a, K.zero
    assert up+a*vp/root == f and a*um/root+vm == g
    assert avg(3, 0) == K.one and not avg(3, 12) and not avg(3, -12)
    assert band(1, 12)**2 == -K.one/K(3)


if __name__ == "__main__":
    zero_fiber()
    # A conjugated column would give b=|alpha|^2, yielding real diagonal entries.
    for width in (1, 3):
        m0 = axial(width, K.one)
        m1 = axial(width, 1+I/K(1000))
        m2 = axial(width, 1-I/K(1000))
        assert m0 != m1 and m1[0][0] != m2[0][0]
    print(json.dumps(dict(field="Q(zeta_36)", L=L, M=[1,3], p="pi/2",
                          wave_tests=6, zero_fiber=True,
                          graph_difference_02=noncommuting()),
                     sort_keys=True,separators=(",",":")))

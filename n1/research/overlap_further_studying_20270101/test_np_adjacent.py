"""Exact finite series for adjacent-sectors.md, with synthetic errors."""
from fractions import Fraction as Q
from math import factorial as fact

K = 10


def mul(a, b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(K+1)]


def div(a, b):
    assert b[0] == 1
    out = []
    for k, y in enumerate(a):
        out.append(y - sum(out[i]*b[k-i] for i in range(k)))
    return out


def run(xi, x, n):
    eps = Q(1, n)
    exp = [x**i/Q(fact(i)) for i in range(K+1)]
    c = [xi**i/Q(fact(2*i)) for i in range(K+1)]
    ac = [y + eps*(i % 3)/3 for i, y in enumerate(c)]
    pc = [xi*y + eps/(i+1) for i, y in enumerate(c)]
    jc = [eps*(-1)**i for i in range(K+1)]
    a, p, j, model = [mul(exp, s) for s in (ac, pc, jc, c)]
    assert div(j, a) == div(jc, ac)
    assert div(p, a) == div(pc, ac)
    for k in range(K+1):
        bnd = sum(exp[:k+1])
        assert abs(a[k]-model[k])+abs(p[k]-xi*a[k])+abs(j[k]) <= (3+xi)*eps*bnd
        assert (1+x)**k <= 2**k*fact(k)*(1+a[k])
        err = (p[k]-j[k]+p[0]-j[0])/(1+a[k])-xi
        assert abs(err) <= eps*(3+xi)*(bnd+1)/(1+a[k])
        if xi or x:
            assert a[k] > 0
            assert abs((p[k]-j[k])/a[k]-xi) <= eps*(2+xi)*bnd/a[k]
        t = Q(n % 17, n+4)
        v = ((1-t*t)/(1+t*t), 2*t/(1+t*t))
        gain = Q(n**3)
        ell = Q(n**4, k+1)
        b = (j[k]-gain*ell*v[0], -gain*ell*v[1])
        restore = ell + sum(y*z for y, z in zip(b, v))/gain
        assert abs(restore)*gain <= abs(j[k])
    if x == n**3:
        assert abs(j[1]) > n
        assert abs(div(j, a)[1]) < 2*eps


for n in (10, 31, 997, 10**8):
    for xi in (Q(0), Q(3, 2)):
        for x in (Q(0), Q(1, n), Q(1, 3), Q(n**3)):
            run(xi, x, n)

# Coefficients of the disjoint, equal-norm translates in Q[i].
u, v = (Q(1, 2), -Q(1, 2)), (Q(1, 2), Q(1, 2))
assert tuple(a+b for a, b in zip(u, v)) == (1, 0)
assert sum(a*a-b*b for a, b in (u, v)) == sum(2*a*b for a, b in (u, v)) == 0
# An empty sector remains admissible under the order-zero addition.
a = [1]+[0]*K
assert a[K] == 0 and 1+a[K] == 1
print("Adjacent Ward series through 10, positive and null limits, 32 contact cases passed")

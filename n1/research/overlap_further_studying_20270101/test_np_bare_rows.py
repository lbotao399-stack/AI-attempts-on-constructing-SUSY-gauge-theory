"""Exact SU(2) checks of the physical cube, Wilson price and shared bump."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import comb, factorial
from random import Random

rng = Random(7006)
one = (1, 0, 0, 0)
zero = (0, 0, 0, 0)


def plus(*args):
    return tuple(map(sum, zip(*args)))


def minus(p, q):
    return tuple(a-b for a, b in zip(p, q))


def conj(p):
    a, b, c, d = p
    return (a, -b, -c, -d)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(p, q):
    a, b, c, d = p
    w, x, y, z = q
    return (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y,
            a*y+c*w+d*x-b*z, a*z+d*w+b*y-c*x)


def ad(p, q):
    return mul(mul(p, q), conj(p))


def element():
    b, c, d = (rng.randrange(-5, 6) for _ in range(3))
    r = b*b+c*c+d*d
    return tuple(F(v, 1+r) for v in (1-r, 2*b, 2*c, 2*d))


def nonlinear(row):
    x, y, z = (minus(p, one) for p in row)
    return plus(mul(x, y), mul(x, z), mul(y, z), mul(mul(x, y), z))


def link(origin, axis):
    u = field[origin & ~(1 << axis), axis]
    return conj(u) if origin & (1 << axis) else u


def path(origin, *dirs):
    ans = one
    for axis in dirs:
        ans = mul(ans, link(origin, axis))
        origin ^= 1 << axis
    return ans


def face(o, i, j, lead=None):
    if lead is None:
        return path(o, i, j, i, j)
    return ad(link(o, lead), face(o ^ (1 << lead), i, j))


cubes = failures = 0
for _ in range(6):
    field = {(o, a): element() for o in range(8) for a in range(3)
             if not (o & (1 << a))}
    for o in range(8):
        for i, j, k in permutations(range(3)):
            left = face(o, i, j), face(o, i, k, j), face(o, j, k)
            right = face(o, j, k, i), face(o, i, k), face(o, i, j, k)
            p, q, r = left
            swapped = mul(path(o, i, j, k), conj(path(o, k, j, i)))
            assert mul(mul(p, q), r) == swapped
            assert mul(mul(right[0], right[1]), right[2]) == swapped
            d2 = minus(plus(*right), plus(*left))
            assert d2 == minus(nonlinear(left), nonlinear(right))
            failures += d2[1:] != (0, 0, 0)
            h = (0, *q[1:])
            assert minus(ad(p, h), h) == plus(
                mul(mul(minus(p, one), h), conj(p)), mul(h, minus(conj(p), one)))
            rp = 2-2*p[0]
            kp = (0, *p[1:])
            a = F(4, 5)
            c = 1-a*a
            B = (0, *d2[1:])
            row = plus(tuple(a*x for x in kp), B)
            assert (rp-c*rp-dot(row, row))/2 == (
                a*a*rp*rp/8-a*dot(kp, B)-dot(B, B)/2)
            cubes += 1
assert failures > cubes//2


# Log-weight derivatives on an exact two-point model of the Haar average.
# At z=0 the normalized prior probabilities include the bumps already.
def bump(t, a, m):
    # Normalized exp[-1/(t+a*z)] from its first order differential equation.
    u = [F(1)]
    for n in range(m):
        u.append((a*u[n]-2*t*a*n*u[n]-a*a*(n-1)*u[n-1]*(n > 0))
                 / ((n+1)*t*t))
    return [v*factorial(i) for i, v in enumerate(u)]


def parts_count(m):
    st = [1]
    for n in range(1, m+1):
        st = [0]+[(st[j]*j if j < n else 0)+st[j-1] for j in range(1, n+1)]
    return sum(st[j]*factorial(j-1) for j in range(1, m+1))


order = 20
for j in range(1, 10):
    a, b = bump(F(1, j), F(2, 3), order), bump(F(1, j+1), F(-3, 4), order)
    u = [(3*x+4*y)/7 for x, y in zip(a, b)]
    assert u[0] == 1
    log = [0]
    for n in range(1, order+1):
        log.append(u[n]-sum(comb(n-1, k-1)*log[k]*u[n-k] for k in range(1, n)))
        assert parts_count(n) <= 6**n*factorial(n)
        # Independently extract the normalized exponential via integer partitions.
        @lru_cache(None)
        def bell(m, top):
            if not m:
                return F(1)
            if not top:
                return F(0)
            return sum((log[top]/factorial(top))**r/factorial(r) *
                       bell(m-r*top, top-1) for r in range(m//top+1))
        assert factorial(n)*bell(n, n) == u[n]
    assert u[2] != u[1]**2
print(f"Passed {cubes} oriented cubes, {failures} nonlinear examples, "
      f"Wilson rows and nine shared collars to degree {order}")

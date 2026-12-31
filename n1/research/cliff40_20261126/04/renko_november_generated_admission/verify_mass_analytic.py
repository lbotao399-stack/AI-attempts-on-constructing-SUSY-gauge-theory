"""Exact complex finite fixtures for actual_mass_analytic_disc.md; no gauge estimates."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
import json


@dataclass(frozen=True)
class G:
    a: F = F(0)
    b: F = F(0)

    @staticmethod
    def cast(x):
        return x if isinstance(x, G) else G(F(x))

    def __add__(self, x):
        x = G.cast(x)
        return G(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.a, -self.b)

    def __sub__(self, x):
        return self + -G.cast(x)

    def __rsub__(self, x):
        return G.cast(x) + -self

    def __mul__(self, x):
        x = G.cast(x)
        return G(self.a*x.a - self.b*x.b, self.a*x.b + self.b*x.a)

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = G.cast(x)
        den = x.a*x.a + x.b*x.b
        return self * G(x.a/den, -x.b/den)

    def __rtruediv__(self, x):
        return G.cast(x) / self

    def __pow__(self, n):
        if n < 0:
            return (1/self)**(-n)
        out = G(F(1))
        for _ in range(n):
            out *= self
        return out

    def __bool__(self):
        return bool(self.a or self.b)


def mat(a, b, c, d):
    return ((G.cast(a), G.cast(b)), (G.cast(c), G.cast(d)))


def add(a, b):
    return tuple(tuple(a[i][j]+b[i][j] for j in range(2)) for i in range(2))


def neg(a):
    return tuple(tuple(-v for v in row) for row in a)


def mul(a, b):
    return tuple(tuple(sum((a[i][k]*b[k][j] for k in range(2)), G())
                       for j in range(2)) for i in range(2))


def determinant(a):
    return a[0][0]*a[1][1]-a[0][1]*a[1][0]


def inv(a):
    d = determinant(a)
    return mat(a[1][1]/d, -a[0][1]/d, -a[1][0]/d, a[0][0]/d)


def trace(a):
    return a[0][0]+a[1][1]


def pmul(a, b, cap):
    out = [G() for _ in range(cap+1)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i+j <= cap:
                out[i+j] += x*y
    return out


def plog(a, cap):
    assert a[0] == G(F(1))
    x = list(a)
    x[0] = G()
    power = [G(F(1))]
    out = [G() for _ in range(cap+1)]
    for n in range(1, cap+1):
        power = pmul(power, x, cap)
        for k in range(1, cap+1):
            out[k] += F((-1)**(n+1), n)*power[k]
    return out


def pf(k):
    @lru_cache(None)
    def rec(indices):
        if not indices:
            return G(F(1))
        first = indices[0]
        out = G()
        for j in range(1, len(indices)):
            if k[first][indices[j]]:
                out += ((-1)**(j+1)*k[first][indices[j]]
                        * rec(indices[1:j]+indices[j+1:]))
        return out
    return rec(tuple(range(len(k))))


def majorana(a):
    # C M is skew for M=diag(A,A^T) on each spin-colour pair.
    # Site-first ordering: each site has six C-pairs, hence rank twelve.
    k = [[G() for _ in range(24)] for _ in range(24)]
    for i in range(24):
        si, ti = divmod(i, 12)
        for j in range(24):
            sj, tj = divmod(j, 12)
            if ti//2 == tj//2 and ti%2 != tj%2:
                k[i][j] = a[sj][si] if ti%2 == 0 else -a[si][sj]
    assert all(k[i][j] == -k[j][i] for i in range(24) for j in range(24))
    return k


counts = dict(complex_shift_two_defect=0, oriented_rank12_pf=0,
              trace_log_all_orders_through_8=0, rational_disk_constants=0)
for j in range(1, 41):
    a0 = mat(4+F(j, 20), F(1, 3), F(-1, 4), 6+F(j, 25))
    defect = mat(F(1, 11+j), F(1, 13+j), F(-1, 17+j), F(1, 19+j))
    a = add(a0, defect)
    shift = mat(G(F(1, 31+j), F(1, 37+j)), 0, 0,
                G(F(-1, 41+j), F(1, 43+j)))
    r0 = inv(add(a0, shift))
    r = inv(add(a, shift))
    rhs = add(neg(mul(mul(r0, defect), r0)),
              mul(mul(mul(mul(r0, defect), r), defect), r0))
    assert add(r, neg(r0)) == rhs
    counts['complex_shift_two_defect'] += 1

    # Exact finite-rank determinant, its original Pf orientation, and shifts.
    if j <= 10:
        k0, ks = majorana(a), majorana(add(a, shift))
        assert pf(ks)/pf(k0) == (determinant(add(a, shift))/determinant(a))**6
        # The same orientation reversal changes both signs, leaving ratio fixed.
        for k in (k0, ks):
            k[0], k[1] = k[1], k[0]
            for row in k:
                row[0], row[1] = row[1], row[0]
        assert pf(ks)/pf(k0) == (determinant(add(a, shift))/determinant(a))**6
        counts['oriented_rank12_pf'] += 2

    rb = mul(inv(a), shift)
    scalar_det = [G(F(1)), trace(rb), determinant(rb)]
    moment = [G(F(1))]
    for _ in range(6):
        moment = pmul(moment, scalar_det, 12)
    log_moment = plog(moment, 8)
    power = mat(1, 0, 0, 1)
    for n in range(1, 9):
        power = mul(power, rb)
        assert log_moment[n] == F(6*(-1)**(n+1), n)*trace(power)
        counts['trace_log_all_orders_through_8'] += 1

# Rational certificate for all constants in the disk/log transfer.
x = F(6, 31)
partial = sum((x**j/F(factorial(j)) for j in range(10)), F(0))
tail = x**10/F(factorial(10))/(1-x/F(11))
assert partial+tail < F(31, 25)
assert F(31, 25)-1 == F(6, 25)
assert 1-F(6, 25) == F(19, 25)
assert F(31, 25)*F(25, 19) == F(31, 19)
counts['rational_disk_constants'] = 4
print(json.dumps(dict(status='PASS', checks=counts, total=sum(counts.values())), indent=2))

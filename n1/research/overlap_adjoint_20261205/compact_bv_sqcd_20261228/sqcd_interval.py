"""Outward enclosures for two SQCD cutoff integrals. See sqcd_matching.md.

Dyadic half-angle nodes by integer square roots, interval upper Hessian
for the midpoint error, monotone enclosure for a lower bound on the
subtracted logarithms, exact fixed-point summation. Uses IEEE binary64
+, -, *, /, sqrt with an outward ulp. No library quadrature or trig.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt

import numpy as np

SCALE = 2**32
LOW = Fraction(344, 10000)
HIGH = Fraction(35, 1000)


def up(x):
    return np.nextafter(x, np.inf)


def down(x):
    return np.nextafter(x, -np.inf)


def add(x, y):
    return up(x+y)


def mul(x, y):
    return up(x*y)


def div(x, y):
    return up(x/y)


@lru_cache(None)
def _cos(k, n, scale):
    """Bounds for scale*cos(pi*k/n) when n is a power of two."""
    if k == 0:
        return scale, scale
    if 2*k == n:
        return 0, 0
    if 2*k > n:
        a, b = _cos(n-k, n, scale)
        return -b, -a
    a, b = _cos(k, n//2, scale)
    return isqrt(scale*(scale+a)//2), isqrt(scale*(scale+b)//2)+1


def grid(n):
    if n < 16 or n & (n-1):
        raise ValueError("choose a power of two >=16")
    s = 2**46
    bounds = [_cos(k, 2*n, s) for k in range(2*n+1)]
    low = np.array([s-b for _, b in bounds], dtype=float)/s
    high = np.array([s-a for a, _ in bounds], dtype=float)/s
    assert np.all(low <= high) and np.all(high[:-1] < low[1:])
    return low, high


def boxes(n, chunk=100000):
    """Unordered angular cubes, with their orbit size under all permutations."""
    pairs = np.triu_indices(n)
    i, j = pairs
    before = j*(j+1)//2+i
    # List all first pairs in order of second coordinate, then all
    # third/fourth coordinates by repeating their pair i*(i+1)/2 + i+1 times.
    order = np.argsort(before)
    m = (i+1)*(i+2)//2
    ends = np.cumsum(m)
    assert ends[-1] == comb(n+3, 4)
    for start in range(0, int(ends[-1]), chunk):
        row = np.arange(start, min(start+chunk, ends[-1]))
        hi = ends.searchsorted(row, side="right")
        lo = order[row+m[hi]-ends[hi]]
        a, b, c, d = i[lo], j[lo], i[hi], j[hi]
        wt = 24//((1+(a == b)+(a == c)+(a == d))*(1+(b == c)+(b == d))*(1+(c == d)))
        yield (a, b, c, d), wt


def _sum(v, indices):
    # Grid entries are dyadic multiples of 2^-46 and their sum is <=8.
    a, b, c, d = indices
    return (v[a]+v[b])+(v[c]+v[d])


def angles(lo, hi, indices):
    """c=sum u_i, o=sqrt(1+2 sum_{i<j} u_i u_j), both monotone."""
    def omega(v, f):
        a, b, c, d = (v[i] for i in indices)
        # Products of dyadic grid entries need outward rounding.
        prod = f(f(a*b)+f(c*d))
        return f(np.sqrt(f(1+2*f(prod+f((a+b)*(c+d))))))
    return _sum(lo, indices), _sum(hi, indices), omega(lo, down), omega(hi, up)


def bounds_F(c, h, o, p):
    # F=(omega-c+1)/(4(omega+c-1)), for a cell with c>=1/8.
    lower = np.maximum(0, down(down(down(o-h)+1)/(4*up(up(p+h)-1))))
    upper = up(up(up(p-c)+1)/(4*down(down(o+c)-1)))
    return lower, upper


def mass_at(mid, alpha):
    c, h, o, p = mid
    a, b = down(float(alpha)), up(float(alpha))
    f, g = bounds_F(c, h, o, p)
    low = down(1+down(4*a*down(c*c)))
    high = add(1, mul(4*b, mul(h, h)))
    return (down(down(.5/h)-mul(g, mul(high, high))),
            up(up(.5/c)-down(f*down(low*low))))


def derivative(c, h, o, p, n):
    """Cellwise absolute error of the midpoint, both alpha endpoints."""
    a = up(float(HIGH))
    l = down(down(o+c)-1)
    _, f = bounds_F(c, h, o, p)
    bottom = down(2*o*down(l*l))
    d = div(add(1, mul(3, h)), bottom)
    e = add(div(h, bottom), mul(d, add(div(h, down(o*o)), div(2*add(1, div(h, o)), l))))
    r = add(1, mul(4*a, mul(h, h)))
    q = mul(r, r)
    j = mul(mul(16*a, h), r)
    jj = add(mul(16*a, r), mul(mul(128*a, a), mul(h, h)))
    x = add(add(mul(d, q), mul(f, j)), div(.5, down(c*c)))
    y = add(add(mul(e, q), mul(2*d, j)), add(mul(f, jj), div(1, down(c*down(c*c)))))
    # 22/7 > pi, and sum sup sin^2(p_i) <= 2*h.
    return mul(up(484/(49*24*n*n)), add(4*x, mul(2*h, y)))


def primitive(t, lower, f):
    """P or Q of section 4. Both formulas agree at r=1/4."""
    ratio = f(f(8*t*f(t*t))/3)
    sq = f(t*t)
    if lower:
        return np.where(t <= .25, ratio, f(sq+f(-1/48)))
    return np.where(t <= .25, sq, f(ratio+f(1/48)))


def high_X(c, s):
    """Upper bound at fixed c with the extremal value of sin^2 sum s."""
    # c and k are exact dyadic numbers with at most 50 fractional and integer bits in total.
    k = c-1
    o = np.sqrt(np.maximum(0, add(mul(k, k), s)))
    upper, lower = up(o), down(np.sqrt(np.maximum(0, down(down(k*k)+s))))
    # Use independent bounds on numerator and denominator. 's' is a
    # chosen endpoint, not an approximation to be perturbed here.
    r = add(1, mul(4*up(float(HIGH)), mul(c, c)))
    return mul(mul(r, r), div(up(upper-k), 4*down(lower+k)))


def residual_bound(c, h, lower_sine, upper_sine):
    """Integral lower bound valid simultaneously for every positive mass eigenvalue."""
    B = down(.5/h)
    small = h <= 1
    out = np.empty_like(c)
    # If K<=2, B-X >= 1/4-2*a*K-a^2*K^3 = D > 0.
    k = 2*h[small]
    a = up(float(HIGH))
    d = down(.25-add(mul(2*a, k), mul(mul(a, a), mul(k, mul(k, k)))))
    out[small] = down(d*down(2*B[small]-.25))
    big = ~small
    if np.any(big):
        u = c[big]
        v = h[big]
        s = upper_sine[big]
        top = high_X(u, np.where(u < 1, lower_sine[big], s))
        x = np.maximum(top, high_X(v, s))
        b = B[big]
        out[big] = np.minimum(down(primitive(b, True, down)-primitive(x, True, up)),
                              down(primitive(b, False, down)-primitive(x, False, up)))
    return out


def fixed_sum(values, weights):
    if not np.isfinite(values).all() or np.max(abs(values), initial=0) >= 256:
        raise ArithmeticError("fixed-point range failure")
    # <= 100000 samples, coefficient <= 24, magnitude < 2^40.
    return int(np.sum(np.floor(SCALE*values).astype(np.int64)*weights, dtype=np.int64))


def verify(n=128):
    """Return certified lower bounds on I1(LOW), -I1(HIGH) and the residual integral."""
    if not (32 <= n <= 256) or n & (n-1):
        raise ValueError("use a power of two from 32 to 256")
    if np.finfo(float).nmant != 52:
        raise RuntimeError("IEEE binary64 required")
    low, high = grid(n)
    l, u = low[:-1:2], high[2::2]
    mid_l, mid_h = low[1::2], high[1::2]
    # sin^2 p = 1 - (u-1)^2. Each interval is on one side of pi/2.
    a = np.maximum(abs(l-1), abs(u-1))
    b = np.maximum(0, np.maximum(l-1, 1-u))
    s_lo = np.maximum(0, down(1-up(a*a)))
    s_hi = up(1-down(b*b))
    z1 = z2 = z3 = count = 0
    for indices, wt in boxes(n):
        c, h, o, p = angles(l, u, indices)
        keep = c >= .125
        assert np.all(h[~keep] < 1)
        c0 = np.maximum(.125, c)
        err = derivative(c0, h, o, p, n)
        mid = angles(mid_l, mid_h, indices)
        mid = np.maximum(.125, mid[0]), np.maximum(.125, mid[1]), mid[2], mid[3]
        v1 = down(mass_at(mid, LOW)[0]-err)
        v2 = down(-mass_at(mid, HIGH)[1]-err)
        z1 += fixed_sum(np.where(keep, v1, 0), wt)
        z2 += fixed_sum(np.where(keep, v2, -7/16), wt)
        def sum_bound(t, f):
            w, x, y, z = (t[i] for i in indices)
            return f(f(w+x)+f(y+z))
        res = residual_bound(c, h, sum_bound(s_lo, down), sum_bound(s_hi, up))
        z3 += fixed_sum(res, wt)
        count += int(wt.sum())
    assert count == n**4
    return tuple(Fraction(z, SCALE*n**4) for z in (z1, z2, z3))


if __name__ == "__main__":
    for name, value in zip(("I1(low)", "-I1(high)", "stability"), verify(), strict=True):
        print(f"{name} >= {value} ({float(value):.10f})")
        assert value > 0

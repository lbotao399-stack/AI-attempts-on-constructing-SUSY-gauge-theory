"""Charged reference geometry and the neutral four-AP alias test.
All arithmetic uses integers, including outward rounding of radicals.
"""
from dataclasses import dataclass
from itertools import combinations, product
import json
from math import isqrt

PLANES = tuple(combinations(range(4), 2))


def geometry(n, L):
    # Use shifted coordinates on the coarse cell [0,n), then v=Lx+(L-1)/2
    # on the fine lift. Angles are in units pi/(Ln)^2 for the lower spin.
    m = L*n
    r = (L-1)//2
    assert L*((n//32-1)//2)+r == (m//32-1)//2
    count = 0
    for bits in product((0, 1), repeat=6):
        a, b, c, d, e, f = bits
        if (a*f+b*e+c*d) % 2 == 0:
            continue
        k = dict(zip(PLANES, bits))
        if not a*f:
            k[0, 2] *= -1
        if a*f != b*e:
            k[0, 3] *= -1
        assert a*f-k[0, 2]*e+k[0, 3]*d == 1

        def straight(x, i):
            v = [L*u+r for u in x]
            total, crossings = 0, 0
            for s in range(L):
                total += sum(k[j, i]*v[j] for j in range(i))
                if v[i] == m-1:
                    crossings += 1
                    total -= m*sum(k[i, j]*v[j] for j in range(i+1, 4))
                v[i] = (v[i]+1) % m
            assert crossings == (x[i] == n-1)
            assert v == [L*u+r for u in forward(x, i)]
            return total

        def forward(x, i):
            return tuple((z+int(j == i)) % n for j, z in enumerate(x))

        for x in product((0, n-1), repeat=4):
            for i, j in PLANES:
                raw = (straight(x, i)+straight(forward(x, i), j)
                       -straight(forward(x, j), i)-straight(x, j))
                wrap = x[i] == x[j] == n-1
                assert raw == k[i, j]*(L*L-wrap*m*m)
                assert (raw+wrap*bits[PLANES.index((i, j))]*m*m-k[i, j]*L*L) % (2*m*m) == 0
                count += 1
    assert count == 28*16*6
    return count


D = 1 << 180


def ceil_div(x, y):
    return -((-x)//y)


@dataclass(frozen=True)
class I:
    lo: int
    hi: int

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, b):
        b = iv(b)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, a):
        return iv(a)+(-self)

    def __mul__(self, b):
        b = iv(b)
        products = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(products)//D, ceil_div(max(products), D))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = iv(b)
        assert b.lo > 0
        return self*I(D*D//b.hi, ceil_div(D*D, b.lo))

    def root(self):
        assert self.lo >= 0
        u = isqrt(D*self.hi)
        return I(isqrt(D*self.lo), u+int(u*u != D*self.hi))

    def fourth(self):
        x = self*self
        return x*x

    def encloses(self, lo, hi, scale=1):
        return self.lo*scale >= D*lo and self.hi*scale <= D*hi

    def endpoints(self, scale=10**8):
        return [self.lo*scale//D, ceil_div(self.hi*scale, D)]


def iv(x):
    if isinstance(x, I):
        return x
    assert type(x) is int
    return I(D*x, D*x)


def axes(n):
    # cos,sin of k*pi/(3n) for k=-1,1,3, shifted by 2*pi*l/3.
    assert n >= 4 and n & (n-1) == 0
    c, s = iv(1)/2, iv(3).root()/2
    for _ in range(n.bit_length()-1):
        c, s = ((1+c)/2).root(), ((1-c)/2).root()
    result = {}
    for k in (-1, 1, 3):
        ck, sk = (c, k*s) if k != 3 else (c*(4*c*c-3), s*(3-4*s*s))
        result[k] = []
        for l in (-1, 0, 1):
            cl, sl = (iv(1), iv(0)) if not l else (-iv(1)/2, l*iv(3).root()/2)
            cq, sq = ck*cl-sk*sl, sk*cl+ck*sl
            assert (cq*cq+sq*sq).lo <= D <= (cq*cq+sq*sq).hi
            result[k].append((cq, sq, ((1+2*cq)/3).fourth()))
    return result


def block(n, k):
    # L=3, M=1, p=pi/n*(k,1,1,1). All 81 aliases, offset zero.
    # Return the fourth gamma coefficient divided by -i L^(-3/2).
    table = axes(n)
    blocked = [iv(0)]*4
    wrong = iv(0)
    used = 0
    for alias in product(*(table[j] for j in (k, 1, 1, 1))):
        cosines, sines, weights = zip(*alias)
        mass = 3-sum(cosines)
        root = (mass*mass+sum(s*s for s in sines)).root()
        assert root.lo > 0
        weight = iv(1)
        for w in weights:
            weight *= w
        for j, sine in enumerate(sines):
            v = sine/(root+mass)
            blocked[j] += weight*weight*v/3
            if j == 3:
                wrong += weight*v/3
        used += 1
    assert used == 81
    projected = wrong/(1+sum(x*x for x in blocked))
    return wrong, projected


def check(n):
    (w0, p0), (w1, p1), (w3, p3) = (block(n, k) for k in (-1, 1, 3))
    # Exact interval sign and scaling checks, without floating point.
    assert (w0-w1).lo <= 0 <= (w0-w1).hi
    assert (p0-p1).lo <= 0 <= (p0-p1).hi
    diff = (w3+w0-2*w1)/n
    assert (w1/n).encloses(15, 17, 100)
    assert diff.encloses(-11, -10, 100)
    assert (p1*n).encloses(1, 2)
    assert (p3*n).encloses(1, 2)
    return [(w1/n).endpoints(), diff.endpoints(), (p1*n).endpoints()]


if __name__ == "__main__":
    assert __debug__
    data = dict(straight=sum(geometry(n, L) for n, L in
                             [(96, 3), (288, 9), (32*3**300, 3)]),
                scale=10**8, precision=180, aliases=81,
                intervals={str(n): check(n) for n in [32, 64, 128, 256]})
    print(json.dumps(data, sort_keys=True, separators=(",", ":")))

"""Exact finite identities entering the mass-independent restricted Ward-zero proof."""
from fractions import Fraction as F

from sympy import Matrix, Rational, cancel, series, sin, symbols


def spatial_clover():
    # The two leaves at each of the two spatial plaquette origins give twice
    # the spatial average of the sine. The induced electric mean is zero.
    v = symbols("v")
    spatial = (0, 1, -1)
    differences = [spatial[(i+1)%3]-s for i,s in enumerate(spatial)]
    assert differences == [1, -2, 1]
    magnetic = 2*sum(sin(v*j) for j in differences)/3
    assert (magnetic - Rational(2,3)*(2*sin(v)-sin(2*v))).expand() == 0
    assert sum(sin(v*j) for j in spatial) == 0
    assert series(magnetic, v, 0, 5).removeO() == Rational(2,3)*v**3


def clock_support():
    for t in range(12, 513):
        q = (t-2)//3
        n = 3*t
        active = {k*t+1+3*r+k for k in range(3) for r in range(q)}
        assert len(active) == 3*q and all(1 <= j%t <= t-2 for j in active)
        counts = [sum((j+lag)%n in active for j in active) for lag in (t-1,t,t+1)]
        assert counts == [0, 0, 3*q-1]
    print("501 exact temporal support triples")


def ward_rows():
    a, forward, reverse, magnetic, x0, x1, excess = symbols("a f b B X0 X1 lambda", nonzero=True)
    slope = (a-1/a)/2

    def levels(f, b, electric, field):
        return Matrix([2*(field*b-electric*f), 2*(field*f-electric*b),
                       -2*electric*f, -2*electric*b])

    pplus, pminus, _, _ = levels(forward, reverse, x0, magnetic**2)
    previous = levels(forward/a, reverse*a, x1, magnetic**2)
    following = levels(forward*a, reverse/a, x1, magnetic**2*(1+excess))
    dpplus, dpminus, dqplus, dqminus = (following-previous)/2
    top = 2*(dpplus*dqminus-dpminus*dqplus)
    bottom = -2*(pplus*dqminus+pminus*dqplus)
    scale = 8*slope*x1*magnetic**2
    assert cancel(bottom/scale-(forward**2-reverse**2)) == 0
    assert cancel(top/scale-forward**2*(slope+excess*a/2)
                  -reverse**2*(-slope+excess/(2*a))) == 0
    # Here z represents a^(2t), including the complete reverse thermal arc.
    z = symbols("z")
    target = (1-a*a)*(1-z)/(a*a+z)
    ratio = slope + excess*(a+z/a)/(2*(1-z))
    assert cancel(ratio.subs(excess, target)) == 0
    assert cancel(ratio.subs(excess, target+excess)-excess*(a+z/a)/(2*(1-z))) == 0


def margins():
    d = F(1,2592)
    # A uniformly quantized flux with theta/d in [11.99,12.01].
    lo, hi = F(1199,100), F(1201,100)
    assert 2*(lo-hi**3*d**2/6)-8*d**4 > 11*(2+4*hi*d)
    assert 6/(1-3*d) < 7
    assert 2/(1-2*d) < 3
    assert -3*15+F(9,2) == -F(81,2)
    assert -2*F(1,3)*F(12,25) == -F(8,25)
    assert 8*F(1,800)*24**2 == F(144,25)
    assert 2*F(4,8)*F(1,10)**2 == F(1,100)
    print("zero-mode signs, pulse tuning, charged gap and pressure coefficients passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    spatial_clover()
    clock_support()
    ward_rows()
    margins()

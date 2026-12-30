"""Cross-check (46)-(57) on exact rational height laws and nonstationary scales."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import prod
from random import Random

R = Random(138615)
CHECKS = Counter()


def test(x, name):
    if not x:
        raise ValueError(name)
    CHECKS[name] += 1


def induction():
    # The powers needed for (48) can be compared at integer L without rounding.
    for l in [*range(3, 105), 1001, 10**9]:
        for b, cost, wanted in [(2, 8, 4), (3, 48, 16), (4, 320, 64)]:
            test(2**(5*(b-1))*l**6 < l**(5*b), "linear step")
            test(2*cost < wanted*l**b, "nonlinear step")
        test(2*2*4*2+2*2**3 == 48, "cubic count")
        test(2*16*2**2+(4*2)**2+3*4*2*4+2*2**4 == 320, "quartic count")
    # Test changes of slot unit and the order of the column factors.
    for turns in range(1, 129):
        ratios = [R.choice([3, 5, 9, 25]) for _ in range(turns)]
        steps = [R.choice([Q(1), Q(3, 2), Q(2)]) for _ in range(turns)]
        hs = [Q(3)]
        for s in steps:
            hs.append(hs[-1] * s)
        order = [Q(R.randrange(8, 30), 25) for _ in ratios]
        # Scalar readings commute, slot changes telescope before estimates.
        normalized = [((hs[i]/hs[i+1])**2 * g / ratios[i]**3)
                      for i, g in enumerate(order)]
        for j in {0, turns, turns//3, turns-1}:
            a = Q(1, prod(ratios))
            send = prod(l**4 * g for l, g in zip(ratios[j:], normalized[j:]))
            test(a*send*hs[-1]**2 == Q(1, prod(ratios[:j]))*prod(order[j:])*hs[j]**2,
                 "incomplete product")
    test(-4 + 7*Q(1, 16) < -1, "summable with site count")


def matrix_changes():
    def mm(A, B):
        a, b, c, d = A
        e, f, g, h = B
        return (a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h)

    def inv(A):
        a, b, c, d = A
        return tuple(v/(a*d-b*c) for v in (d, -b, -c, a))

    def seq(matrices):
        a = (Q(1), Q(0), Q(0), Q(1))
        for b in matrices:
            a = mm(a, b)
        return a

    def change():
        return (Q(1), Q(R.randrange(-2, 3), 20),
                Q(R.randrange(-2, 3), 20), Q(1))

    for k in range(2, 27):
        comparison = [change() for _ in range(k)]
        gauges = [change() for _ in range(k)] + [seq([])]
        fitted = [mm(mm(inv(gauges[i]), comparison[i]), gauges[i+1]) for i in range(k)]
        for j in range(k):
            test(mm(gauges[j], seq(fitted[j:])) == seq(comparison[j:]),
                 "ordered one-end comparison")
    a, b = (1, 1, 0, 1), (1, 0, 1, 1)
    test(mm(a, b) != mm(b, a), "reversing the order can fail")


def field(hp, hn, heights):
    # hp and hn count quaternionic zero pairs. heights lists c^2 with multiplicity.
    a = {(hp, hn): Q(1)}
    for c in heights:
        b = defaultdict(Q)
        for (i, j), v in a.items():
            b[i, j] += c*v
            b[i+1, j+1] += (1-c)*v
        a = b
    return a


def value(poly, x, y):
    return sum(v*x**i*y**j for (i, j), v in poly.items())


def laws():
    # Multiple bare fields project to each of the three observed values.
    # All nullities and coefficients are exact at zero, with no inverse.
    rows = []
    for top in range(-4, 5):
        for extra in [0, 1, 2]:
            for obs in range(3):
                hp = 2*max(0, top)+extra
                hn = 2*max(0, -top)+extra
                heights = [Q(R.randrange(1, 100), 100) for _ in range(5)]
                g = Q(R.randrange(0, 11), 11)
                p = field(hp, hn, heights)
                rows.append((top, extra, obs, heights, g, p))
                for m in [Q(1, 7), Q(2, 3)]:
                    z = Q(5, 2)
                    diag = m**(hp+hn)*prod(c+(1-c)*m**2 for c in heights)
                    test(value(p, m, m) == diag, "height determinant")
                    test(value(p, m*z, m/z) == diag*z**(2*top), "signed tilt")
                if extra > 0:
                    test(value(p, 1, 0) == value(p, 0, 1) == 0, "extra kernel pair")
    z0 = sum(g*p.get((0, 0), 0) for _, _, _, _, g, p in rows)
    test(z0 > 0, "positive denominator")
    by_obs = defaultdict(Q)
    c = defaultdict(Q)
    for top, extra, obs, heights, g, p in rows:
        for (i, j), v in p.items():
            by_obs[obs, i, j] += g*v/z0
        if not extra:
            c[obs, top] += g*prod(heights)/z0
    for top in range(-4, 5):
        for obs in range(3):
            test(by_obs[obs, 2*max(top, 0), 2*max(-top, 0)] == c[obs, top], "pure stratum")
    # Use an absolute norm at radius r. Here b11=0 is sufficient.
    r = Q(1, 8)
    bound = sum(abs(v)*r**(i+j) for (_, i, j), v in by_obs.items())
    for m in [Q(1, 16), Q(1, 64), Q(1, 100), Q(1, 10**4), Q(1, 10**12)]:
        probs = defaultdict(Q)
        for top, _, obs, _, g, p in rows:
            probs[obs, top] += g*value(p, m, m)/z0
        z = sum(probs.values())
        v = m/r
        test(1 <= z <= 1 + bound*v**2, "diagonal correction")
        for top in range(-4, 5):
            err = Q(0)
            for obs in range(3):
                loc = sum(u*m**(i+j) for (o, i, j), u in by_obs.items()
                          if o == obs and i-j == 2*top)
                test(probs[obs, top] == loc, "measured Fourier coefficient")
                err += abs(probs[obs, top]/z - m**(2*abs(top))*c[obs, top])
            test(err <= (bound + bound**2)*v**(2*abs(top)+2), "variation remainder")
        moment = sum(16*top**2*x for (_, top), x in probs.items())/z
        first = 16*sum(c[o, t] for o in range(3) for t in [-1, 1])
        test(abs(moment - m**2*first) <= (256*bound + 16*bound**2)*v**4, "moment remainder")
        test(abs(moment/(2*m*m) - first/2) <= (128*bound + 8*bound**2)*v**4/m**2,
             "pressure remainder")


if __name__ == "__main__":
    induction()
    matrix_changes()
    laws()
    print(f"PASS {sum(CHECKS.values())} rational checks in {len(CHECKS)} groups")

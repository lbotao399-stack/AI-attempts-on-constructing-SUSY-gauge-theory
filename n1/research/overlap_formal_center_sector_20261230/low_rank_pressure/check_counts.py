"""Integer cross multiplication for the squared tests. Rational mixtures use raw heights."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod, lcm, factorial
import json


def shells():
    # x = 1/2. Common denominator d gives slots and budgets in squared units.
    d = 4 * lcm(*range(1, 9))**5
    t = [0] + [d // (4*j**5) for j in range(1, 9)]
    b, w = d//2, d//4
    menu = [0, t[7], t[4], t[2], t[1], b, d]
    trials = cuts = ties = extra = 0
    for n in range(1, 8):
        for a in combinations_with_replacement(menu, n):
            trials += 1
            ts = t[1:n+1]
            h = [prod(a[r:]) for r in range(n+1)]
            weights = [prod(ts[:r]) for r in range(n+1)]
            c = prod(max(i, j) for i, j in zip(a, ts))
            assert c == max(i*j for i, j in zip(h, weights))
            if any(i == j for i, j in zip(a, ts)):
                ties += 1

            def floor(u):
                return prod(max(i, u) for i in a)

            def count(u):
                return sum(i <= u for i in a)

            active = [k for k in range(n+1)
                      if (not k or count(t[k]) >= k) and count(t[k+1]) <= k]
            assert len(active) == 1
            k = active[0]
            assert c == weights[k]*h[k]
            val = floor(t[k+1])
            assert t[k+1]**k*h[k] <= val <= t[k]**k*h[k]
            assert val*(k+1)**(5*k) >= c*factorial(k)**5
            if k:
                assert val*k**(5*k) <= c*factorial(k)**5

            # The equality witness can be a height or a threshold.
            found = False
            for y in sorted(set(a + (b,) + tuple(t[1:n+2])) - {0}):
                price = prod(max(v, y) for v in ts)
                assert price == max(q*y**(n-r) for r, q in enumerate(weights))
                assert floor(y)*price >= c*y**n
                found |= floor(y)*price == c*y**n
            assert found

            deep = count(w)
            assert c*b**deep <= floor(b)*w**deep
            for r in range(n+1):
                cuts += 1
                j = max(0, deep-r)
                assert b**(r+j)*h[r] <= floor(b)*w**j
                if a.count(0) > r:
                    extra += 1
                    assert h[r] == 0
    return {"spectra": trials, "ties": ties, "cuts": cuts, "surplus": extra}


def mixtures():
    # K = 6, shaped according to the true quartet convention. These are
    # synthetic dependent fields, with probability paid BEFORE any division.
    results = []
    for h in (0, 1):
        m = 3-h
        spectra = [(F(0),)*h + sum(((v,v) for v in a), ()) + (F(1),)*h
                   for a in combinations_with_replacement(
                       [F(0), F(1,16), F(1,4), F(1,2), F(1)], m)]
        mu = [1+(19*i+4*i*i) % 23 for i in range(len(spectra))]

        def integ(f):
            return sum(weight*f(a) for weight,a in zip(mu, spectra))

        z = [integ(lambda a: prod(a[r:])) for r in range(7)]
        assert z[h] > 0
        if h:
            assert z[0] == 0 and z[-1] == z[-2]
        for k in range(1,m+1):
            r = h+2*k
            assert all(a[r-2] == a[r-1] for a in spectra)
            assert z[r-2] == integ(lambda a: prod(a[r:])*a[r-1]**2)
            assert z[r-1]**2 <= z[r-2]*z[r]
            assert integ(lambda a: prod(a[r:]) if a.count(0) == r else 0) > 0
        # On each open interval with fixed counts, coefficients of
        # y Q'(y) equal those of the unnormalized count integral.
        breaks = sorted({v for a in spectra for v in a})
        for lo, hi in zip(breaks, breaks[1:]):
            y = (lo+hi)/2
            def c(a):
                return prod(max(y,v) for v in a)
            def n(a):
                return sum(v <= y for v in a)
            def derivative(a):
                return sum(prod(max(y,a[j]) for j in range(6) if j != i)
                           for i in range(6) if a[i] < y)
            assert y*integ(derivative) == integ(lambda a: c(a)*n(a))
            if lo == 0:
                assert integ(lambda a: prod(a[h:]) if n(a)==h else 0) == z[h]
        results.append({"parity": h, "fixtures": len(spectra), "z": str(z[h]),
                        "first_mean_square": str(z[h]/z[h+2])})
    return results


if __name__ == "__main__":
    print(json.dumps({"shell": shells(), "mixture": mixtures()},
                     sort_keys=True, separators=(",", ":")))

"""Finite product laws for the two positive masses and the marked projection test."""
from collections import Counter
from math import cos, exp, fsum, log, pi, sin, sqrt
from random import Random

rng = Random(172026)
results = Counter()


def le(tag, x, y):
    if x > y + 2e-11*max(1., abs(y)):
        raise AssertionError((tag, x, y))
    results[tag] += 1


def eq(tag, x, y):
    le(tag, abs(x-y), 0.)


def product_law(M, r, draws):
    def raw(m, w, hs):
        # One factor per complex slot, counting all degeneracies.
        return w*exp(.25*fsum(log(c*c+(1-c*c)*m*m) for c in hs))

    def law(m):
        mass = [raw(m, w, hs) for w, hs in draws]
        z = fsum(mass)
        return z, [p/z for p in mass]

    zm, minus = law(M*sqrt(1-r))
    zp, plus = law(M*sqrt(1+r))
    z, center = law(M)
    affinity = fsum(sqrt(x*y) for x, y in zip(plus, minus))
    tv = fsum(abs(x-y) for x, y in zip(plus, minus))/2
    le("overlap", 1-tv, affinity)
    le("unit", affinity, 1.)
    terms = []
    for (_, hs), w in zip(draws, center):
        y2 = [(M*M*(1-c*c)/(c*c+M*M*(1-c*c)))**2 for c in hs]
        T = fsum(y2)
        le("kernel", hs.count(0.), T)
        prod = exp(fsum(log(1-r*r*v) for v in y2)/8)
        le("lower", exp(-r*r*T/(8*(1-r*r))), prod)
        le("upper", prod, exp(-r*r*T/8))
        terms.append(w*prod)
    eq("affinity", affinity, z/sqrt(zm*zp)*fsum(terms))


def record():
    n = rng.randint(2, 24)
    keys = [rng.randrange(-1000, 1001) for _ in range(20)]
    guess = [rng.choice(keys) for _ in range(190)]
    actual = [a+rng.choice([0, 0, -4, -2, 10, 24]) for a in guess]
    weights = [rng.randint(1, 100) for _ in guess]
    total = sum(weights)
    p = sum(w for a, b, w in zip(guess, actual, weights) if a == b)/total
    upper = 0.
    for i in range(1, n):
        s = pi*i/(2*n)
        marks = Counter()
        for a, b, w in zip(guess, actual, weights):
            marks[a] += w*complex(cos(s*b/2), sin(s*b/2))/total
        z = fsum(w*cos(s*(b-a)/2) for a, b, w in zip(guess, actual, weights))/total
        bound = fsum(abs(v) for v in marks.values())
        le("joint rotated", abs(z), bound)
        upper = max(upper, bound)
    le("record", p, 1/n+upper)


if __name__ == "__main__":
    for _ in range(120):
        rows = []
        for _ in range(12):
            hs = []
            for _ in range(7):
                hs += [rng.choice((0., 1., .125, .01, rng.random()))]*4
            rows.append((rng.uniform(.25, 3.), hs))
        product_law(rng.choice([.001, .05, .25, .9]), rng.uniform(.1, .96), rows)
        record()
    # A constant observation agrees exactly. The underlying binomial
    # laws at two positive masses separate as the intensity grows.
    r, M = .5, .1
    last = 1.
    for k in range(6, 25):
        L = 2**k
        a = M*M*(1-r)
        b = M*M*(1+r)
        u, v = sqrt(a/(L+a)), sqrt(b/(L+b))
        e = ((u-v)**2+(sqrt(1-u*u)-sqrt(1-v*v))**2)/2
        affinity = exp(2*L*L*log(1-e))
        le("separation", affinity, last)
        last = affinity
    le("hidden", last, 1e-12)
    print("PASS", sum(results.values()), "checks", dict(results))

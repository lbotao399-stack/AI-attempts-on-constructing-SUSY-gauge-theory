"""Exact finite probes for the cutoff reduction.

Complex coordinates are pairs of rationals. The stress trace uses independent
scalar, scale and contact errors. No finite input asserts an asymptotic bound.
"""

from fractions import Fraction as Q
from itertools import product


def require(test, name):
    if not test:
        raise ArithmeticError(f"finite cell regression in {name}")


def z(x, y=0):
    return Q(x), Q(y)


def add(*xs):
    return tuple(sum(col, Q()) for col in zip(*xs))


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def scale(a, x):
    return a*x[0], a*x[1]


def bar(x):
    return x[0], -x[1]


def mul(x, y):
    return x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def norm2(x):
    return mul(bar(x), x)[0]


def dot(x, y):
    return add(*(mul(s, t) for s, t in zip(x, y, strict=True)))


def action(w, matrix):
    # Flattened row order is SS, ST, TS, TT.
    return dot([mul(bar(a), b) for a in w for b in w], matrix)


def repair(w, v, coefficient):
    two, derivative, four = v[:2], v[2], v[3:]
    d = dot(w, two)
    e = sub(action(w, four), scale(coefficient, derivative))
    out = [sub(x, mul(bar(a), d)) for a, x in zip(w, two, strict=True)]
    out.append(derivative)
    out.extend(sub(x, mul(mul(a, bar(b)), e))
               for (a, b), x in zip(product(w, repeat=2), four, strict=True))
    require(dot(w, out[:2]) == z(0), "conservation")
    require(out[2] == v[2] and action(w, out[3:]) == scale(coefficient, v[2]),
            "action or derivative row")
    size = max(norm2(d), norm2(e))
    require(all(norm2(sub(x, y)) <= size for x, y in zip(v, out, strict=True)),
            "entry price")
    return out, size


def direction(t, u, v):
    return scale((1-t*t)/(1+t*t), u), scale(2*t/(1+t*t), v)


def corrections():
    # Unit axes, phases, two non-real components, both signs of the small leg.
    phases = [z(1), z(0, -1), z(Q(3, 5), Q(4, 5))]
    angles = [Q(0), Q(1), Q(-1), Q(1, 3), Q(3), Q(-2, 7)]
    vectors = [direction(t, u, v) for t, u, v in product(angles, phases, phases)]
    frame = [(Q(1), Q(1), Q(1), Q(1)), (Q(3, 8), Q(5), Q(7, 3), Q(3, 4))]
    count = 0
    mixed = [z(j-3, 2*j+1) for j in range(7)]
    for w, (r, lam, s, h) in product(vectors, frame):
        require(sum(map(norm2, w)) == 1, "direction")
        gain = lam**2/(r*s**2*h**2)
        factors = [s**2*h**2]*2 + [h**4] + [s**2*h**6]*4
        for a in [Q(-1, 5), Q(0), Q(33)]:
            rows = [scale(k, x) for k, x in zip(factors, mixed, strict=True)]
            out, size = repair(w, rows, a/gain)
            require(size > 0 and repair(w, out, a/gain)[0] == out, "retraction")
            raw = [scale(1/k, x) for k, x in zip(factors, out, strict=True)]
            require(scale((lam/r)**2, action(w, raw[3:])) == scale(a/r, raw[2]),
                    "frame units")
            count += 1

    # Reference T = Z = c = 1 and all three subleading norms equal one.
    # The threshold is 1/(64*4*4). Test imperfect cells inside that budget.
    reference = [z(0), z(1), z(1), z(1), z(0, 1), z(-1), z(0, -1)]
    delta, threshold = Q(1, 65536), Q(1, 1024)
    for sign, u, v in product([-1, 1], phases, phases):
        w = direction(sign*delta, u, v)
        rows = [add(x, scale(delta, phases[i % 3])) for i, x in enumerate(reference)]
        coeff = 1 + sign*delta
        out, cost = repair(w, rows, coeff)
        require(0 < cost <= (threshold-delta)**2, "positive error margin")
        require(max(norm2(sub(x, y)) for x, y in zip(out, reference, strict=True))
                <= threshold**2 and Q(1, 4) <= coeff, "threshold comparison")
        count += 1
    return vectors, count


def transfer(vectors):
    # A prescribed action on w, arbitrarily large on its orthogonal line.
    # Choose the residual at the allowed half-column, attaining the price 4.
    count = 0
    for w, k, transverse in product(vectors, [2, 3], [0, 10**40]):
        w0 = z(Q(3, 5)), z(0, Q(4, 5))
        perp = scale(-1, bar(w[1])), bar(w[0])
        h, s, lam, r, m, weight = map(Q, [2, 5, 7, 11, 13, 17])
        image = [add(scale(m, mul(x, dot(list(map(bar, w)), w))),
                     scale(transverse, mul(y, dot(list(map(bar, perp)), w))))
                 for x, y in zip(w0, perp, strict=True)]
        norm = sum(map(norm2, image))
        require(norm == m*m, "only one transfer column")
        start = 2*k*m*lam
        residual = [sub(scale(start, x), scale(k*lam, y))
                    for x, y in zip(w0, image, strict=True)]
        require(sum(map(norm2, residual)) == (start/2)**2, "half-column")
        initial = start**2/(k*k*r)
        budget = norm*s**2*h**2/weight
        floor = initial/(16*budget)
        require(initial == 4*norm*lam**2/r and floor == weight*lam**2/(4*r*s**2*h**2),
                "sharp combined floor")
        count += 1
    return count


def trace():
    count = 0
    for ratio, vol, x, scalar, left, right in product(
            [Q(1, 113), Q(5, 3)], [1, 81], [Q(-8), Q(0), Q(7, 5)],
            [0, 10**80, -10**90], [-1, 0, 1], [-1, 0, 1]):
        # The algebra is independent of the value of the positive constant c.
        c, a, eps, q = Q(19, 6), Q(2, 13), Q(1, 1009), Q(-41, 17)
        rv = ratio*vol
        contacts = [rv*(q+left*eps)/a]*4
        t = sum(contacts)
        remainder = right*c*4*rv*eps/a
        sample = c*t - remainder
        theta_a, mark_a = Q(-19), Q(211)
        theta_p, mark_p = t+ratio*theta_a, sample+ratio*mark_a
        err_a = -mark_a - x*theta_a - scalar
        err_p = -mark_p - x*theta_p - ratio*scalar
        contrast = err_p-ratio*err_a
        require(-sample == x*t+contrast, "common counterterm")
        require((x+c)*t+contrast == remainder, "scalar recentering")
        require(all(abs(a*y-rv*q) <= rv*eps for y in contacts), "diagonal contact")
        energy = sample/(c*4*rv)
        require(abs(a*energy-q) == abs(left-right)*eps, "two errors with signs")
        count += 1
    require(49*1730+2 == 84772, "panel price")
    w, floor, eps = Q(13), Q(3, 14), Q(2, 37)
    a = floor/w
    q = -84772*eps
    e = (q-2*eps)/a
    require(-e == 84774*eps*w/floor, "one-sided cutoff estimate")
    for cap in [Q(0), Q(2, 3), Q(10)]:
        e = (4*cap*w+2)/a
        require(e <= (4*cap+2)*w**2/floor, "absolute cutoff estimate")
    return count


vectors, repairs = corrections()
print(f"PASS {repairs} rational cell corrections, {transfer(vectors)} column transfers, "
      f"{trace()} scalar stress contrasts and the one-sided cutoff price")

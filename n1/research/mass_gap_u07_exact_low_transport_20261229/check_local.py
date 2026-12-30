"""Exact finite-iteration regressions, including the bad-set price.

The rational contractions are models of the hypotheses. The periodic
test checks position support, including antiperiodic seam transport.
No distribution on physical link histories is inferred from these cases.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import runpy


REC = runpy.run_path(str(Path(__file__).with_name("check_recovery.py")))
basis, diag, diff, dot, eye, gram, mm, mv, proj, psd, scale, sq, sub, times, trans, vecadd = (
    REC[x] for x in "basis diag diff dot eye gram mm mv proj psd scale sq sub times trans vecadd".split()
)
SEED = 202612292301
RNG = Random(SEED)
COUNTS = Counter()


def check(name, condition):
    if not condition:
        raise ArithmeticError(name)
    COUNTS[name] += 1


def add(a, b):
    return tuple(vecadd(x, y) for x, y in zip(a, b, strict=True))


def vector(n):
    return tuple(Q(RNG.randrange(-9, 10), RNG.randrange(1, 10)) for _ in range(n))


def cap(a, radius2):
    return psd(sub(scale(radius2, eye(len(a[0]))), gram(a)))


def frame(n, turns):
    out = list(eye(n))
    for _ in range(turns):
        i, j = RNG.sample(range(n), 2)
        v, w = out[i], out[j]
        out[i] = vecadd(times(Q(3, 5), v), times(Q(4, 5), w))
        out[j] = diff(times(Q(3, 5), w), times(Q(4, 5), v))
    result = tuple(out)
    check("orthonormal frame", gram(result) == eye(n))
    return result


def sequence(a, f, steps):
    # Direct recursion, checked against the independent geometric sum below.
    missing = sub(eye(len(f)), gram(a))
    out = scale(Q(0), trans(a))
    yield out
    for _ in range(steps):
        out = add(trans(a), mm(missing, f, out))
        yield out


def cases(a, f, core, low, c, r, delta, stop, good):
    m, n = len(a), len(a[0])
    i = eye(n)
    missing = sub(i, gram(a))
    u = mm(missing, f)
    check("raw contraction", cap(a, 1))
    check("filter contraction", cap(f, 1))
    check("core in low", mm(low, core) == core and mm(core, low) == core)
    check("filter pass", cap(mm(sub(i, f), core), delta**2))
    check("filter stop", cap(mm(sub(i, low), f), stop**2))
    check("loss to missing", psd(sub(missing, gram(missing))))
    check("exposure classification", psd(sub(scale(c*c, low), mm(low, missing, low))) == good)
    if good:
        check("stop-band threshold", c*c + 4*stop <= r*r < 1)
        check("filtered energy", psd(sub(scale(r*r, i), mm(trans(f), missing, f))))
        check("iterative contraction", cap(u, r*r))
    else:
        check("bad energy control can fail", not psd(sub(scale(r*r, i), mm(trans(f), missing, f))))
    series = scale(Q(0), trans(a))
    power = i
    prev = None
    for j, decoder in enumerate(sequence(a, f, 8)):
        t = mm(decoder, a)
        check("geometric path sum", series == decoder)
        series = add(series, mm(power, trans(a)))
        power = mm(power, u)
        check("global lift", cap(decoder, j))
        check("global pullback", cap(t, j))
        if good:
            check("local lift", cap(decoder, 1/(1-r*r)))
            check("local pullback", cap(t, 1/(1-r*r)))
            check("all core approximation", cap(mm(sub(i, t), core), (r**j+delta/(1-r))**2))
        if prev is not None:
            check("error recurrence", sub(i, t) ==
                  add(mm(u, sub(i, mm(prev, a))), mm(missing, sub(i, f))))
            check("energy recursion", psd(sub(add(eye(m),
                  mm(trans(prev), trans(f), missing, f, prev)), gram(decoder))))
        for wave in [Q(1, 10**7), Q(7, 3), Q(10**9)]:
            lift, measured = scale(1/wave, decoder), scale(wave, a)
            check("physical scalar", mm(lift, measured) == t)
            check("inverse wave price", cap(lift, Q(j)/wave**2))
            v, y, row = vector(n), vector(m), vector(n)
            z = mv(f, v)
            az = mv(a, z)
            lhs = vecadd(mv(trans(a), y), mv(missing, z))
            noise = diff(y, az)
            check("exact energy", sq(lhs) == sq(y)+sq(z)-sq(az)-sq(noise)+sq(mv(trans(a), noise)))
            raw = mv(trans(lift), row)
            check("read via output", dot(raw, mv(measured, v)) == dot(row, mv(t, v)))
            check("coefficient cap", wave**2*sq(raw) <= j*sq(row))
        prev = decoder


def trials():
    # The low space has a transition mode and a two-dimensional pass band.
    # A different left and right frame also tests the order of the factors.
    for turn in range(5):
        n, m = 6, 5
        u, v = frame(n, turn+2), frame(m, turn+1)
        core = proj(u, (1, 1, 0, 0, 0, 0))
        low = proj(u, (1, 1, 1, 0, 0, 0))
        delta = Q(1, 256)
        stop = Q(1, 256)
        f = proj(u, (Q(1), 1-delta, Q(1, 2), stop, 0, 0))
        a = ( (Q(24, 25), 0, 0, Q(7, 25), 0, 0),
              (0, Q(1), 0, 0, 0, 0),
              (0, 0, Q(99, 101), 0, Q(-20, 101), 0),
              (0, 0, 0, 0, 0, 0),
              (0, 0, 0, 0, 0, Q(1, 2**30)) )
        a = mm(v, a, trans(u))
        check("genuine noncommutation", mm(gram(a), f) != mm(f, gram(a)))
        cases(a, f, core, low, Q(7, 25), Q(1, 2), delta, stop, True)
        cases(mm(a, sub(eye(n), core)), f, core, low, Q(7, 25), Q(1, 2),
              delta, stop, False)
    # Arbitrarily small nonzero singular values rule out a uniform lift cap.
    for t in range(1, 25):
        j = t*t
        z = 1-Q(1, j)
        d = Q(0)
        for _ in range(j):
            d = Q(1, t)+z*d
        check("bad scalar recurrence", d == t*(1-z**j))
        check("square-root growth is needed", Q(j, 4) < d*d <= j)
        check("failed reading can keep a nonzero error", t == 1 or 1-d/t >= Q(1, 4))

def propagation():
    for n in [26, 34]:
        for holonomy in [1, -1]:
            # S is the signed cyclic shift. The last pair crosses the seam.
            def dist(x, y):
                return min(abs(x-y), n-abs(x-y))

            shift = tuple(times(holonomy if i == n-1 else 1, basis(n, (i+1) % n))
                          for i in range(n))
            check("signed shift", gram(shift) == eye(n))
            f = scale(Q(1, 4), add(scale(2, eye(n)), add(shift, trans(shift))))
            roots = list(range(1, n, 2))
            a = tuple(times(Q(1, 2), vecadd(basis(n, i), shift[i])) for i in roots)
            check("seam sign retained", a[-1][0] == Q(holonomy, 2))
            check("local row contraction", cap(a, 1))
            check("positive averaging polynomial", psd(f) and cap(f, 1))
            check("local polynomial in signed Laplacian",
                  f == sub(eye(n), scale(Q(1, 4), gram(sub(eye(n), shift)))))
            for steps, d in enumerate(sequence(a, f, 4)):
                if steps == 0:
                    check("initial zero", all(not any(row) for row in d))
                    continue
                radius = 1 + (steps-1)*3
                t = mm(d, a)
                check("no output beyond reach",
                      all(not d[i][j] or dist(i, root) <= radius
                          for i in range(n) for j, root in enumerate(roots)))
                check("no input beyond reach",
                      all(not t[i][j] or dist(i, j) <= radius+1 for i in range(n) for j in range(n)))
                check("nontrivial boundary", t[0][n-1]*holonomy > 0)
                check("local field bound", cap(t, steps))
                # A gauge sign at each microscopic and retained site changes both ends.
                signs = diag(tuple(Q(RNG.choice([1, -1])) for _ in range(n)))
                outsigns = diag(tuple(Q(RNG.choice([1, -1])) for _ in roots))
                other = list(sequence(mm(outsigns, a, signs), mm(signs, f, signs), steps))[-1]
                check("site gauge covariance", other == mm(signs, d, outsigns))


def pricing():
    # Direct variation of an approximate low identity. Every denominator,
    # coefficient and history weight used below is rational.
    for mass in [Q(1, 3), Q(1, 2**24)]:
        for fine in [False, True]:
            for failed in [Q(0), Q(1, 2**19), Q(1)]:
                for j in range(1, 11):
                    a = ((Q(1), Q(0), Q(0)), (Q(0), Q(4, 5), Q(0)))
                    b = ((Q(1), Q(0), Q(0)), (Q(0), Q(0), Q(1, 2)))
                    d = Q(1, 4)
                    r, delta, bound = Q(2, 3), Q(1, 2**14), Q(3, 2)
                    f = diag((Q(1), 1-delta, Q(0)))
                    prices = []
                    u, v = vector(3), vector(3)
                    radius2 = max(sq(u), sq(v))
                    for array in (a, b):
                        lift = list(sequence(array, f, j))[-1]
                        t = mm(lift, array)
                        left, right = mv(trans(t), u), mv(trans(t), v)
                        # A two-level model from the endpoint values of the GW circle.
                        diff0 = sum((u[i]*v[i]-left[i]*right[i] for i in range(2)), Q(0))
                        diff1 = u[2]*v[2]-left[2]*right[2]
                        prices.append(abs(diff0)*((1-mass)/mass+fine) + abs(diff1)*fine)
                    epsilon = r**j+delta/(1-r)
                    good = ((1+bound**2)/d + epsilon*(1+bound)/mass)*radius2
                    bad = (1+j)/mass*radius2
                    check("good marked sum", prices[0] <= good)
                    check("bad marked sum", prices[1] <= bad)
                    paid = (1-failed)*prices[0] + failed*prices[1]
                    check("two branch charge", paid <= (1-failed)*good+failed*bad <= good+failed*bad)


if __name__ == "__main__":
    trials()
    propagation()
    pricing()
    print("PASS", sum(COUNTS.values()), "exact checks in", len(COUNTS), "groups, seed", SEED)

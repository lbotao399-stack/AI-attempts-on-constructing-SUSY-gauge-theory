"""Exact auxiliary-history tests for the integrated Ward and cutoff bounds."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path
from random import Random
from runpy import run_path


mod = run_path(str(Path(__file__).with_name("check_spectrum.py")))
add, scale, minus, row, dot, mul, vadd, tr, times, pairs, pf, model, height2 = (
    mod[name] for name in "add scale minus row dot mul vadd tr times pairs pf model height2".split())
CHECKS = 0


def check(test, name):
    global CHECKS
    if not test:
        raise ArithmeticError(name)
    CHECKS += 1


def price(n, m):
    return factorial(n)*(m+1)**n


def compare(r, f, b, grid, charge, full, green, comp, m, w, fine, A, R, gamma):
    n = len(r)
    labels = range(n)
    # Each row is evaluated once against each whole space. Keep the signed bins.
    def bins(rows):
        out = {}
        for x, p in grid.items():
            g = times(p, green, scale(-1, charge))
            c = times(p, scale(-1, charge))
            u = times(rows, g, tr(rows))
            v = times(rows, c, tr(rows))
            for i, j in product(labels, repeat=2):
                out[i, j, x] = (1-m)*u[i][j] + (v[i][j] if fine[i, j] else 0)
        return out

    actual, reference = bins(r), bins(comp)
    raw = times(r, full, tr(r))
    contact = times(r, scale(-1, charge), tr(r))
    charge_raw = times(r, charge, tr(f))
    matrix, trimmed = [], []
    changed = []
    for i in labels:
        diff = vadd(r[i], mul(-1, comp[i]))
        e = row(diff, green)
        changed.append((m*dot(e, e), dot(diff, diff)))
        check(dot(r[i], r[i]) <= A*A and dot(comp[i], comp[i]) <= R*R, "primitive budgets")
    for i in labels:
        u, v = [], []
        for j in labels:
            rest = charge_raw[j][i] - charge_raw[i][j] + b[i, j]
            base = raw[i][j]+rest
            total = sum(actual[i, j, x] for x in grid)
            keep = rest if fine[i, j] else contact[i][j]+rest
            check(base == total+keep, "fine unit assigned once")
            high = sum(w(i, j, x)*actual[i, j, x] for x in grid)
            check(base-high == keep+sum((1-w(i, j, x))*actual[i, j, x] for x in grid),
                  "high subtraction includes no other contact")
            u.append(base)
            v.append(base-high)
        matrix.append(u)
        trimmed.append(v)
    high_a, high_b, err = {}, {}, {}
    for i, j in product(labels, repeat=2):
        def total(f):
            return sum(abs(w(i, j, x))*abs(f(x)) for x in grid)

        high_a[i, j] = total(lambda x: actual[i, j, x])
        high_b[i, j] = total(lambda x: reference[i, j, x])
        err[i, j] = total(lambda x: actual[i, j, x]-reference[i, j, x])
        check(high_a[i, j] <= A*A/gamma, "high actual")
        check(high_b[i, j] <= R*R/gamma, "high comparison")
        check(sum(abs(actual[i, j, x]) for x in grid) <= A*A/m, "mass estimate")
        # Squared four-term Cauchy bound. No floating point square root.
        check(err[i, j]**2 <= 4*A*A*sum(changed[k][0]/m+changed[k][1] for k in (i, j)),
              "changed ends on the same draw")
    positions = list(labels)
    original = pairs(matrix, positions)
    low = pairs(trimmed, positions)
    K = price(n, max(abs(x) for line in matrix for x in line))
    envelope = sum(abs(pairs(matrix, list(k))) for d in range(n+1)
                   for k in combinations(labels, d))
    M, delta, e = max(1, A*A/gamma), R*R/gamma, max(err.values())
    check(delta <= 1, "delay")
    expense = 2**n*price(n, M)*K
    small = 2**n*price(n, 1)*delta
    check(abs(low-original) <= expense*e + small*envelope, "intact subwords")
    for prescribed in [[(0, 1)], [(0, 1), (2, 3)], [(0, 1), (0, 1), (1, 2)]]:
        k = len(prescribed)
        mass = sum(abs(low*prod(w(i, j, x)*actual[i, j, x]
                                for (i, j), x in zip(prescribed, heights, strict=True)))
                   for heights in product(grid, repeat=k))
        check(mass == abs(low)*prod(high_a[ij] for ij in prescribed), "independent heights")
        rate = k*M**(k-1)
        estimate = (rate*(expense*M+K)+delta**k*expense)*e+delta**k*(small+1)*envelope
        check(mass <= estimate, "absolute high with signed remainder")
    return original, low, changed, err


def main():
    rng = Random(173935)
    m, A, R = Q(1, 3), Q(1), Q(1, 5)
    zero, top = (Q(0), Q(1)), (Q(1), Q(0))
    c, d = (Q(3, 5), Q(4, 5)), (Q(4, 5), Q(3, 5))
    blocks = [(zero, c, c, top), (c, d, d, top), (zero, c, d, top)]
    bare = [Q(3, 7), Q(1, 7), Q(3, 7)]
    gauge = [Q(1), Q(2, 5), Q(0)]
    conditional = [(Q(1, 3), Q(2, 3)), (Q(4, 5), Q(1, 5)), (Q(1, 2),)*2]
    weights = [bare[i]*gauge[i]*prod(height2(m, x*x) for x, _ in z)
               for i, z in enumerate(blocks)]
    norm = sum(weights)
    check(norm > 0 and weights[-1] == 0, "support")
    avg = {}
    denom = second = numerator = expected = Q(0)
    for i, data in enumerate(blocks):
        if not gauge[i]:
            continue
        one, _, _, charge, D, grid = model(data, i)
        Z = add(scale(m, one), scale(1-m, D))
        vac = pf(times(charge, Z))
        g = scale(0, D)
        for x, p in grid.items():
            g = add(g, scale(1/height2(m, x), p))
        inv = times(g, tr(Z))
        green = times(minus(one, D), inv)
        full = times(inv, scale(-1, charge))
        size = len(D)
        projected = 0
        for h, prob in enumerate(conditional[i]):
            prob *= bare[i]
            mass = prob*gauge[i]*vac/norm
            projected += mass
            denom += mass
            second += mass*vac
            labels = range(4)

            def rows(bound):
                return tuple(tuple(Q(rng.randrange(-1, 2), 4)*bound for _ in range(size))
                             for _ in labels)

            r, t, f = rows(A), rows(R), rows(A)
            b = {(j, k): Q(rng.randrange(-3, 4), 11) for j, k in product(labels, repeat=2)}
            fine = {(j, k): (h+j+k) % 2 == 1 for j, k in product(labels, repeat=2)}
            for massive, closed in product((False, True), repeat=2):
                gamma = m if massive else c[0]

                def w(j, k, x):
                    y = height2(m, x) if massive else x
                    hit = y >= gamma*gamma if closed else y > gamma*gamma
                    return Q((-1)**(j+k+h), 1+(j*k % 2)) if hit else Q(0)

                u, low, changed, errs = compare(r, f, b, grid, charge, full, green, t, m,
                                                w, fine, A, R, gamma)
                test = Q((-1)**h, 1+i)
                numerator += prob*gauge[i]*vac*(test*u)
                expected += mass*test*u
                for j, k in product(labels, repeat=2):
                    key = massive, closed, j, k
                    er, paid, touch = avg.get(key, (Q(0),)*3)
                    avg[key] = (er+mass*errs[j, k],
                                paid+mass*sum(changed[z][0] for z in (j, k)),
                                touch+mass*sum(changed[z][1] for z in (j, k)))
                check(low == u or any(w(j, k, x) for x in grid
                                      for j, k in product(labels, repeat=2)), "empty cut")
        check(projected == weights[i]/norm, "same projected probability")
    check(denom == 1 and expected == numerator/norm, "one common Haar denominator")
    check(second != 1 and expected != 0 and expected != numerator, "normalization negative controls")
    for er, paid, touch in avg.values():
        check(er*er <= 4*A*A*(paid/m + touch), "integrated comparison")
    check(any(avg[True, True, j, k][0] != avg[True, False, j, k][0]
              for j, k in product(range(4), repeat=2)), "kernel threshold retained")
    check(any(avg[False, True, j, k][0] != avg[False, False, j, k][0]
              for j, k in product(range(4), repeat=2)), "ordinary threshold retained")
    print(f"PASS {CHECKS} exact history, two-end, sharp selector and subword checks")


if __name__ == "__main__":
    main()

"""Exact overlap, root, rotation, and deterministic sign tests."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from random import Random


def check(ok, what):
    if not ok:
        raise ValueError(what)


def mass(f):
    return sum(t*t for t in f.values())


def make_row(rng):
    # First component is the level. Repeated corners at different levels
    # remain different cells but use the same rotation at their root.
    f = defaultdict(lambda: Q(0))
    for _ in range(16):
        j = rng.randrange(4)
        x = tuple(rng.randrange(3**(3-j))*3**j for _ in range(4))
        f[j, x] += Q(rng.choice((-1, 1)), 8)
    check(0 < mass(f) <= 1, "row budget")
    return dict(f)


def columns(f, g, axis=None, noise=False):
    a = defaultdict(lambda: Q(0))
    for (i, x), f0 in f.items():
        for (j, y), g0 in g.items():
            if axis is not None and any(x[t] != y[t] for t in range(4) if t != axis):
                continue
            h, k = 3**i, 3**j
            size = 1
            for u, v in zip(x, y):
                size *= max(0, min(u+h, v+k)-max(u, v))
            if not size:
                continue
            check(size == min(h, k)**4, "common lifts")
            overlap = Q(size, h*h*k*k)
            check(overlap == Q(1, 9**abs(i-j)), "entry power")
            birth = Q(min(h, k)-1, 54) if noise else Q(1)
            a[x, y] += f0*g0*overlap*birth
    return a


def root_energy(f):
    out = defaultdict(lambda: Q(0))
    for (_, x), v in f.items():
        out[x] += v*v
    return out


def row_tests():
    rng = Random(611700)
    tests = margins = retained = 0
    for _ in range(86):
        f = make_row(rng)
        g = make_row(rng)
        for axis, noise in ((None, False), (None, True), (0, False), (1, False)):
            a = columns(f, g, axis, noise)
            energy = root_energy(f)
            alpha = max(energy.values())
            diagonal = sum(abs(t) for (x, y), t in a.items() if x == y)
            check(diagonal <= Q(5, 4), "root diagonal")
            if axis is not None:
                check(sum(map(abs, a.values())) <= Q(3, 2), "aligned absolute overlap")
            for j in range(6):
                cap = Q(5, 4)*((2*j+1)*alpha+Q(1, 4*9**j))
                check(mass(a) <= cap, "width band")
                margins += 1
            xvals = {x: rng.randrange(-3, 4) for x in energy}
            ff = columns(f, f, axis, noise)
            val = sum(t*xvals[x]*xvals[y] for (x, y), t in ff.items())
            check(0 <= val <= Q(5, 4)*mass(xvals), "root norm")
            for j in range(6):
                cap = ((2*j+1)*alpha+Q(1, 4*9**j))*mass(xvals)
                check(val <= cap, "synthesis")
                margins += 1
            if axis is not None:
                check(val <= Q(3, 2)*alpha*mass(xvals), "strong aligned")
            for threshold in (Q(0), Q(1, 64), Q(1, 32), Q(1, 16)):
                ef = root_energy(f)
                eg = root_energy(g)
                left = {k: v for k, v in f.items() if ef[k[1]] > threshold}
                right = {k: v for k, v in g.items() if eg[k[1]] > threshold}
                small = columns(left, right, axis, noise)
                for (x, y), value in a.items():
                    if x == y:
                        continue
                    check(small.get((x, y), 0) == value*(ef[x] > threshold)*(eg[y] > threshold),
                          "both large roots")
                    retained += 1
            tests += 1
    return tests, margins, retained


def sharp():
    for m in range(1, 41):
        delta = Q(1, 9**m)
        num = [81**j-81**(j-1) for j in range(1, m+1)]
        check(sum(num)*delta**2 == 1-delta**2, "sharp budget")
        second = sum(Q(n, 3)*delta**2/81**j for j, n in enumerate(num, 1))
        check(second == Q(80*m, 243)*delta**2, "tree logarithm")
    return 40


def signs():
    # Two independent signs at four fine sites, plus the unchanged group.
    choices = tuple(product((-1, 1), repeat=4))
    functions = ((1, 0, 1, 0), (1, -2, 2, 1), (-1, -2, 3, 0), (0, 2, 1, -1))
    pairs = [(a, b, u, v) for a in range(3) for b in range(a)
             for u in functions for v in functions]
    costs = []
    squared = [0]*len(pairs)
    for p, q in product(choices, repeat=2):
        group = ((1,)*4, p, q)
        cost = 0
        for t, (a, b, u, v) in enumerate(pairs):
            d = sum(x*y*s*r for x, y, s, r in zip(u, v, group[a], group[b]))
            cost += abs(d)
            squared[t] += d*d
        costs.append(cost)
    for i, (_, _, u, v) in enumerate(pairs):
        check(squared[i] == len(costs)*sum(x*x*y*y for x, y in zip(u, v)), "sign moment")
    check(min(costs)*len(costs) < sum(costs), "one simultaneous choice")
    # Exact endpoint orthogonality using the first component under half turns.
    edges = [(i, j) for i in range(5) for j in range(5) if i != j]
    for i, j in edges:
        for k, l in edges:
            moment = sum(x[i]*x[j]*x[k]*x[l] for x in product((-1, 1), repeat=5))
            check(moment == 32*({i, j} == {k, l}), "opposite orientations")
    return len(costs)*len(pairs), len(edges)**2


if __name__ == "__main__":
    a, b, c = row_tests()
    p, q = signs()
    print(f"PASS {a} row pairs, {b} band estimates, {c} retained terms, "
          f"{sharp()} sharp depths, {p} sign sums, {q} endpoint pairings")

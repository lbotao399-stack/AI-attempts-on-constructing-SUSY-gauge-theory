#!/usr/bin/env python3
"""Finite exact checks of the algebra. No sampling or cutoff assertion."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import floor, prod

checks = Counter()


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    checks[name] += 1


# Noncommuting products in M_2(Q). The linear functional need not be a trace.
identity = (1, 0, 0, 1)


def mm(x, y):
    return tuple(sum(x[2*i+k]*y[2*k+j] for k in range(2)) for i, j in product(range(2), repeat=2))


def matrix_word(w):
    z = identity
    for x in w:
        z = mm(z, x)
    return z


def translate(x, c):
    return tuple(a-c*b for a, b in zip(x, identity))


def functional(w, params):
    a, b, c, d, vac = params
    if not vac:
        return Q(0)
    return Q(a*w[0]+b*w[1]+c*w[2]+d*w[3], vac)


def ordered():
    words = [
        ((2, 1, 0, 0), (0, 1, -2, 1), (-1, 1, 0, 2)),
        ((0, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, -1)),
        ((3, -2, -2, 1), (-1, -1, 1, 1), (1, 2, 3, 4)),
    ]
    densities = [(1, 2, 3, 2, 3), (1, -3, 2, -1, 0), (-2, 1, 0, 1, -1)]
    for ix, d in enumerate(densities):
        e = densities[(ix+1) % len(densities)]
        for fields in words:
            for n in range(6):
                seq = tuple(fields[j % 3] for j in range(n))
                shift = tuple(Q((j*3+ix) % 7-3, 7) for j in range(n))
                w = tuple(translate(x, z) for x, z in zip(seq, shift))
                main = matrix_word(w)
                raw = [functional(main, t) for t in (d, e)]
                spread = 0
                changes = []
                expanded = [0, 0]
                for mask in product((False, True), repeat=n):
                    small = matrix_word(x for x, b in zip(seq, mask) if b)
                    factor = prod(-z for z, b in zip(shift, mask) if not b)
                    y = [functional(small, t) for t in (d, e)]
                    changes.append(abs(y[0]-y[1]))
                    spread += abs(factor)
                    for k in range(2):
                        expanded[k] += y[k]*factor
                check("ordered expansion", raw == expanded)
                check("all scalar coefficients", spread == prod(1+abs(z) for z in shift))
                check("word difference bound", abs(raw[0]-raw[1]) <= max(changes)*spread)
                check("uniform scalar bound", spread <= Q(10, 7)**n)
                if not d[-1]:
                    check("zero denominator", raw[0] == 0)
                if n >= 2 and functional(matrix_word(reversed(w)), d) != raw[0]:
                    checks["reversal changes the answer"] += 1
            # Centering cancels numerical contacts for a normalized expectation.
            # With denominator zero the words vanish, not the operators.
            for f, a in product(fields, (Q(0), Q(2, 11), Q(-5, 7))):
                f1 = translate(f, -a)
                old = translate(f, functional(f, d))
                new = translate(f1, functional(f1, d))
                prefix, suffix = fields[:2], fields[2:]
                check("two-sided contact removal",
                      functional(matrix_word((*prefix, old, *suffix)), d) ==
                      functional(matrix_word((*prefix, new, *suffix)), d))
                if d[-1]:
                    check("exact centering", old == new)
                elif a != 0:
                    check("zero case needs functional", old != new)


def addto(out, key, c):
    out[key] = out.get(key, Q(0)) + c
    if not out[key]:
        del out[key]


def wedge(x):
    r = {}
    for (a, b), z in x.items():
        if a != b:
            addto(r, tuple(sorted((a, b))), z if a < b else -z)
    return r


def singlet(i, j, z=1):
    return {(3*i+k, 3*j+k): z for k in range(3)}


def multiply(x, y):
    # Sparse multiplication on ordered exterior monomials.
    out = {}
    for a, c in x.items():
        for b, d in y.items():
            if set(a).isdisjoint(b):
                sign = (-1)**sum(i > j for i in a for j in b)
                addto(out, tuple(sorted(a+b)), c*d*sign)
    return out


def colors():
    turns = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    group = [(r, s) for r in range(3) for s in turns]
    pairs = tuple(combinations(range(4), 2))
    for i in range(12):
        y = {}
        for r, s in group:
            addto(y, i//3*3+(i+r) % 3, s[i % 3])
        check("no single letters", not y)
    basis = set()
    for i, j in product(range(12), repeat=2):
        y = {}
        for r, s in group:
            p = (i//3*3+(i+r) % 3, j//3*3+(j+r) % 3)
            addto(y, p, s[i % 3]*s[j % 3])
        z = singlet(i//3, j//3, 4) if i % 3 == j % 3 else {}
        check("twelve color actions", y == z)
        if wedge(y):
            basis.add(tuple(sorted(wedge(y))))
        q = wedge({(i, j): 1})
        opposite = wedge({(j, i): -1})
        check("exterior exchange", q == opposite)
        for k in range(12):
            h = {(k,): 1}
            check("even element passes one letter", multiply(q, h) == multiply(h, q))
    check("exactly six disjoint supports", len(basis) == 6 and len(set().union(*basis)) == 18)
    raw = {**singlet(1, 0, Q(1, 2)), **singlet(0, 1, Q(-1, 2))}
    target = wedge(singlet(0, 1, -1))
    check("half and sign", wedge(raw) == target and len(target) == 3)
    check("do not exchange in free algebra", raw != singlet(0, 1, -1))
    for i, j in pairs:
        v = wedge(singlet(i, j))
        dual = {tuple(a for a in range(12) if a not in (3*i, 3*j)): 1}
        for k, l in pairs:
            p = multiply(dual, wedge(singlet(k, l)))
            check("six coefficient probes", bool(p) == ((i, j) == (k, l)))
        for length in (0, 1, 2, 3):
            left = {tuple(range(length)): -2}
            right = {tuple(range(11-length, 12)): 3}
            check("prefix and suffix", multiply(multiply(left, v), right) ==
                  multiply(left, multiply(v, right)))


def jets():
    for seed in range(1, 13):
        for color in range(3):
            noise = [[Q((i+2)*(j*j+3)+seed*(3+color+i*3-j), 5+color)
                      for j in range(4)] for i in range(4)]
            b = [[noise[i][j]-noise[j][i] for j in range(4)] for i in range(4)]
            def potential(x):
                return [sum(x[i]*b[i][j]/2 for i in range(4)) for j in range(4)]
            check("origin", potential([0]*4) == [0]*4)
            point = [Q((-1)**k*(seed+k), 5) for k in range(4)]
            a = potential(point)
            check("radial gauge", sum(x*y for x, y in zip(point, a)) == 0)
            for i in range(4):
                step = [x+(k == i) for k, x in enumerate(point)]
                value = potential(step)
                for j in range(4):
                    check("first derivative", value[j]-a[j] == b[i][j]/2)
                    check("constant curvature", b[i][j]/2-b[j][i]/2 == b[i][j])


# Six-dimensional coefficient systems over Q. Solve by exact row reduction.
dim = range(6)


def eye():
    return [[Q(i == j) for j in dim] for i in dim]


def apply(a, x):
    return [sum(y*z for y, z in zip(row, x)) for row in a]


def mult(a, b):
    return [list(row) for row in zip(*(apply(a, c) for c in zip(*b)))]


def scale(a, s):
    return [[s*x for x in row] for row in a]


def solve(a, b):
    m = [list(row)+[z] for row, z in zip(a, b)]
    for j in dim:
        pivot = next((i for i in range(j, 6) if m[i][j]), None)
        if pivot is None:
            return None
        m[pivot], m[j] = m[j], m[pivot]
        m[j] = [c/m[j][j] for c in m[j]]
        for i in dim:
            if i != j:
                m[i] = [x-m[i][j]*y for x, y in zip(m[i], m[j])]
    return [row[-1] for row in m]


def norm(x):
    return max(map(abs, x))


def systems():
    for n in range(2, 35):
        mass = Q(1, n**3)
        factor = 1/(1-mass)
        check("two slots", 1 < factor <= 2 and factor*(1-mass) == 1)
        unit = [[Q((11*n+5*i-3*j) % 7-3, 11) if i > j else Q(i == j)
                 for j in dim] for i in dim]
        zero = [row.copy() for row in unit]
        # Same small scale as the target, without a lower bound on singular values.
        tiny = Q(1, 2**(n+2))
        zero[0] = [tiny*y for y in zero[0]]
        positive = scale(zero, factor)
        target = [-tiny, 0, 0, 0, 0, 0]
        a, b = solve(positive, target), solve(zero, target)
        check("both systems", apply(positive, a) == target == apply(zero, b))
        check("solution direction", [factor*z for z in a] == b)
        check("division goes the wrong way", [z/factor for z in a] != b)
        check("bounded coordinates", norm(b) <= 5 and norm(a) <= norm(b))
        check("coordinate difference", norm([x-y for x, y in zip(a, b)]) == mass*norm(b))
        read = [Q((-1)**i*(i+1), 8) for i in dim]
        read0 = [x+Q(2*i-3, 9*n) for i, x in enumerate(read)]
        val = sum(x*y for x, y in zip(read, a))
        val0 = sum(x*y for x, y in zip(read0, b))
        cost = 6*norm(b)*(norm([x-y for x, y in zip(read0, read)])+mass*norm(read))
        check("ordered transfer price", abs(val0-val) <= cost)
        # Agreement in five independent directions need not determine the sixth.
        for omitted in dim:
            y = [v+Q(j == omitted, 9) for j, v in enumerate(a)]
            fixed = [z.copy() for z in positive]
            # Correct one column so that y is the unique preimage for the same target.
            z = apply(fixed, y)
            for j in dim:
                fixed[j][0] += (target[j]-z[j])/y[0]
            check("alternative solution", solve(fixed, target) == y)
            observed = [k for k in dim if k != omitted]
            check("any five can miss", all(a[k] == y[k] for k in observed) and a != y)
        # Absolute closeness of coefficients is insufficient, even with identity detector.
        perturbed = [row.copy() for row in zero]
        perturbed[0][0] += tiny
        c = solve(perturbed, target)
        check("small coefficient change", tiny < Q(1, n))
        check("preimages still separated", abs(c[0]-b[0]) == Q(1, 2))
        # A shared single preimage does not require agreeing in all six directions.
        step = [row.copy() for row in zero]
        for i in dim:
            step[i][1] += (i+1)*tiny
            step[i][0] -= (i+1)*tiny*b[1]/b[0]
        check("one target suffices", step != zero and solve(step, target) == b)
        blind = eye()
        blind[0] = blind[1]
        check("blind probe rejected", solve(blind, b) is None)
    for n in (0, 1, 2, 10, 50):
        m = Q(n, 2)
        h = 1/max(Q(1, 2), 1-m)
        check("bounded early extension", 0 < h <= 2 and
              (h*(1-m) == 1 if m <= Q(1, 2) else h == 2))


# The six spin pairs carry the second exterior power of four sign reflections.
def simultaneous():
    pairs = list(combinations(range(4), 2))
    actions = []
    for mu in range(4):
        v = [1-2*int(mu in ij) for ij in pairs]
        actions.append([[s*Q(i == j) for j in dim] for i, s in enumerate(v)])

    def one(a, p):
        b = mult(p, mult(a, p))
        return [[(v+w)/2 for v, w in zip(x, y)] for x, y in zip(a, b)]

    def average(a, ps):
        for p in ps:
            a = one(a, p)
        return a

    for n in range(1, 16):
        f = Q(n+3, n)
        a = [[Q((2*i+5*j+n) % 11-4, i+j+1) for j in dim] for i in dim]
        b = scale(a, f)
        if n < 3:
            # Deliberate mismatch before the chosen tail.
            b[0][0] += 5
        aa, bb = average(a, actions), average(b, actions)
        check("only tail matched", (bb == scale(aa, f)) == (n >= 3))
        check("double average", average(aa, actions) == aa and average(bb, actions) == bb)
        check("order independence", average(a, reversed(actions)) == aa)
        check("invariant diagonal", all(aa[i][j] == (a[i][j] if i == j else 0)
                                        for i, j in product(dim, repeat=2)))
        for p in actions:
            check("covariance of both", mult(aa, p) == mult(p, aa) and mult(bb, p) == mult(p, bb))


def conj(z):
    return (z[0], -z[1])


def times(z, w):
    return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])


def plus(values):
    v = list(values)
    return (sum(z[0] for z in v), sum(z[1] for z in v))


def c2(z):
    return sum(t*t for t in z)


def inner(a, b):
    return plus(times(conj(z), w) for z, w in zip(a, b))


def plane():
    for n in range(1, 40):
        h = Q(3, 5*n)
        for k in range(4):
            shift = [Q((-1)**j*(j+2+k), 7) for j in range(4)]
            shift[k] += Q(3, 10)
            q = [floor(x/h) for x in shift]
            error = [x-i*h for x, i in zip(shift, q)]
            check("signed floor", all(0 <= x < h for x in error))
            check("Euclidean residual", sum(x*x for x in error) <= 4*h*h)
            if any(int(x/h) != i for x, i in zip(shift, q)):
                checks["truncation is not floor"] += 1

        def spin(i, j):
            return (Q((i+1)*(j+3)-n, 7*n), Q(3*i-5*j+n, 4*n))

        rows = [[spin(i, j) for j in range(4)] for i in range(5)]
        c = [spin(i+1, i+3) for i in range(len(rows))]
        combined = [plus(times(y, z) for y, z in zip(c, x)) for x in zip(*rows)]
        gram = [[inner(x, y) for y in rows] for x in rows]
        form = plus(times(times(conj(c[i]), c[j]), gram[i][j])
                    for i, j in product(range(5), repeat=2))
        check("link form", form == (sum(c2(z) for z in combined), 0))
        wrong = plus(times(times(c[i], c[j]), gram[i][j])
                     for i, j in product(range(5), repeat=2))
        if wrong != form:
            checks["reflection needs conjugate"] += 1
        z = spin(n % 4, 3)
        for t in ((Q(3, 7), 0), (Q(3, 7), Q(1, 5))):
            check("real unit commutes with reflection",
                  (conj(times(t, z)) == times(t, conj(z))) == (t[1] == 0 or not c2(z)))


def block():
    # Each sample is assigned to a single support. The complex rates
    # have Pythagorean norm, so all phase choices are rational.
    units = [(3, 4, 5), (-5, 12, 13), (8, -15, 17), (-7, -24, 25), (0, 0, 0)]
    for n in range(1, 26):
        budget = [0]*4
        pasted = [[(0, 0) for _ in range(n)] for _ in budget]
        readings = []
        for k in range(n):
            a, b, c = units[(n+k) % len(units)]
            phi = (Q(a, c), Q(-b, c)) if c else (0, 0)
            check("phase norm", c2(phi) <= 1)
            check("phase attains modulus", times(phi, (a, b)) == (c, 0))
            tag = (2*k+n+k//3) % len(budget)
            pasted[tag][k] = phi
            budget[tag] += c
            readings.append((a, b))
        for k, probes in enumerate(pasted):
            check("pasted block", plus(times(x, y) for x, y in zip(probes, readings)) ==
                  (budget[k], 0))
        check("uniform block charge", sum(budget) <= len(budget)*max(budget))
        check("disjoint samples", all(sum(c2(z) for z in column) <= 1 for column in zip(*pasted)))

    # At integral and half-integral arguments the transition is 0, 1/2 or 1.
    # No approximation to the interior of the smooth function is used.
    def step(x):
        if x <= 0:
            return 0
        if x >= 1:
            return 1
        if x != Q(1, 2):
            raise ValueError("transition outside exact grid")
        return x

    def roof(x):
        return step(x+1)-step(x)

    for k in range(2, 18):
        d = Q(k, 2)
        m = -floor(-d)+1
        check("four-dimensional tile count", (2*m)**4 <= (6*d)**4)
        profiles = {}
        for a in range(-k, k+1):
            y = Q(a, 2)
            p = {q: roof(y-q) for q in range(-m, m) if roof(y-q)}
            check("telescope", sum(p.values()) == 1)
            check("local tile", all(abs(y-q) <= 1 for q in p))
            profiles[a] = p
        for seed in range(7):
            pt = [(seed*(j+1)-2*j+3) % (2*k+1)-k for j in range(4)]
            pieces = list(product(*(profiles[a].items() for a in pt)))
            check("four-dimensional assembly", sum(prod(t[1] for t in w) for w in pieces) == 1)
            for w in pieces:
                check("returned radius", sum((Q(a, 2)-q[0])**2 for a, q in zip(pt, w)) <= 4)


def moving_forms():
    # A Gram kernel on positive words. Each negative mark is  -1 - label.
    # The reversal in kernel() is independent of the mask implementation.
    columns = ((1, 2, 0, 1), (1, 0, -3, 1), (0, -1, 1, 0))

    def state(word):
        a, b, c, d = matrix_word(columns[t] for t in word)
        return [(a, b), (c, d)]

    def kernel(word):
        split = sum(t < 0 for t in word)
        x = tuple(-1-t for t in reversed(word[:split]))
        y = word[split:]
        return inner(state(x), state(y))

    def reflect(w):
        return tuple(-1-t for t in reversed(w))

    def pieces(w, rates):
        for mask in product((True, False), repeat=len(w)):
            subword = tuple(t for t, keep in zip(w, mask) if keep)
            weight = (1, 0)
            for t, keep in zip(w, mask):
                if not keep:
                    weight = times(weight, tuple(-a for a in rates[t]))
            yield weight, subword

    def direct(w, rates):
        return plus(times(a, kernel(y)) for a, y in pieces(w, rates))

    def column(w, rates):
        weighted = [[times(a, entry) for entry in state(y)] for a, y in pieces(w, rates)]
        return [plus(values) for values in zip(*weighted)]

    words = ((), (0,), (2, 1), (0, 1, 0), (1, 2, 0))
    weights = [(2, 3), (-3, 1), (0, -1), (4, 0), (3, -2)]
    for n in range(2, 13):
        rates = {t: (Q(n+t, 2*n), Q((-1)**n*(t+2), 2*n+1)) for t in range(3)}
        rates.update({-1-t: conj(z) for t, z in rates.items()})
        v = [column(w, rates) for w in words]
        full = {}
        for i, w in enumerate(words):
            p = list(pieces(w, rates))
            check("mask count", len(p) == 2**len(w))
            if len(set(t for _, t in p)) < len(p):
                checks["repeated positions matter"] += 1
            for j, u in enumerate(words):
                value = direct(reflect(w)+u, rates)
                full[i, j] = value
                check("reflected block identity", value == inner(v[i], v[j]))
                if len(w) > 1 and direct(tuple(reversed(reflect(w)))+u, rates) != value:
                    checks["left word must be reversed"] += 1
        q = plus(times(times(conj(weights[i]), weights[j]), x) for (i, j), x in full.items())
        vector = [plus(times(c, x) for c, x in zip(weights, row)) for row in zip(*v)]
        check("changed Gram matrix", q == (sum(map(c2, vector)), 0))
        wrong = rates.copy()
        wrong[-1] = rates[0]
        check("wrong scalar destroys hermiticity",
              direct((-1, 0), wrong) != conj(direct((-1, 0), wrong)))

    # A_N = [[1,2N],[2N,N^2]]. For each fixed c, the leading nonzero
    # coefficient of the quadratic form is positive. Moving bounded
    # c_N = (1,-2/N) gives -3, since the entries are unbounded.
    for n in range(1, 51):
        def quadratic(x, y):
            return x*x+4*n*x*y+n*n*y*y
        check("need a bound on entries", quadratic(1, Q(-2, n)) == -3)
        for x, y in product(range(-3, 4), repeat=2):
            if n*abs(y) >= 4*abs(x) or not y:
                check("fixed coefficients eventually pass", quadratic(x, y) >= 0)


def main():
    ordered()
    colors()
    jets()
    systems()
    simultaneous()
    plane()
    block()
    moving_forms()
    for case in ("repeated positions matter", "left word must be reversed",
                 "reversal changes the answer", "zero case needs functional", "any five can miss",
                 "reflection needs conjugate", "truncation is not floor", "preimages still separated"):
        if not checks[case]:
            raise AssertionError("unexercised failure mode " + case)
    for name, count in sorted(checks.items()):
        print(f"{count:5} {name}")
    print(f"PASS {sum(checks.values())} checks in {len(checks)} groups")


if __name__ == "__main__":
    main()

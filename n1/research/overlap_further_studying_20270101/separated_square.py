"""Recover X squared using only the jet charge, one-loop separated join and spectator translations.

No two-loop product kernels. The only saved data used are the target X and
the linear forms checked on incoming boundaries by detector.py.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import comb, factorial
from pathlib import Path

import quantum_q as Q
from detector import solve, dot

X = Q.read_polynomial(json.loads((Q.HERE / "x.json").read_text())[0])
forms = {
    int(b): Q.read_polynomial(f)
    for b, f in json.loads((Q.HERE / "detector.json").read_text())["functional"].items()
}


def project_scalar(z, n=6):
    """Project after translation. Raising acts on every surviving index."""
    assert all(Q.grade(w)[:2] == (6, 6) for w in z)
    out = z.copy()
    for j in range(1, n + 1):
        z = Q.rotation(z, 0)
        a = z
        for i in range(j):
            a = Q.rotation(a, 1)
        out = Q.plus((1, out), (F((-1) ** j, factorial(j) * factorial(j + 1)), a))
    return out


@lru_cache(None)
def translate(w, n):
    """Taylor coefficient of degree n along the first axis."""
    if not w:
        return [((), 1)] if n == 0 else []
    (l, i, j), *rem = w
    return [
        (((l, i + a, j),) + v, F(c, factorial(a)))
        for a in range(n + 1)
        for v, c in translate(tuple(rem), n - a)
    ]


def metric(l, r):
    if Q.DUAL[l[1:]][0] != r[1:]:
        return 0
    return F(1) / Q.DUAL[l[1:]][1]


def contractions(ll):
    """All three trace pairings of projected adjoint input/output indices."""
    if ll[2][0] == "b":
        for a in range(3):
            yield a, ll[a], metric(ll[(a + 1) % 3], ll[(a + 2) % 3])
    else:
        yield 0, ll[2], metric(ll[0], ll[1])
        for a in (0, 1):
            lab, g = Q.DUAL[ll[1 - a][1:]]
            yield 1 + a, "c" + lab, F(1) / g * int(ll[a][1:] == ll[2][1:])


def candidates():
    """Every mixed 3 -> 1 contribution possible on the two leading terms."""
    out = defaultdict(lambda: defaultdict(F))
    for (l, a), (r, b) in product(X.items(), repeat=2):
        w = l + r
        for pair in combinations([0, 1, 4, 5], 2):
            for ids in (
                [pair + (i,) for i in [2, 3, 6, 7]]
                + ([pair + (4,), pair + (5,)] if pair == (0, 1) else [])
                + ([pair + (0,), pair + (1,)] if pair == (4, 5) else [])
            ):
                if max(ids) < 4 or min(ids) >= 4:
                    continue
                letters = [w[i] for i in ids]
                u = tuple(x for i, x in enumerate(l) if i not in ids)
                v = tuple(x for i, x in enumerate(r, 4) if i not in ids)
                h = sum(i for _, i, j in letters) + 2
                k = sum(j for _, i, j in letters) + 2
                sig = (
                    (-1) ** sum(j not in ids and w[j][0][0] == "c" for j in range(ids[-1]))
                    if letters[-1][0][0] == "c"
                    else 1
                )
                for channel, name, coef in contractions([x[0] for x in letters]):
                    if not coef:
                        continue
                    # Combine symmetric maps on the two equal b slots first.
                    if pair in ((0, 1), (4, 5)):
                        if letters[-1][0][0] == "b":
                            channel = int(channel == 2)
                        else:
                            channel = int(channel != 0)
                    for t in range(h + 1):
                        new = ((name, h - t, k),)
                        label = tuple((int(i >= 4), w[i][0][0], *w[i][1:]) for i in ids), channel, t
                        for y, d in translate(u, t):
                            key, sg = Q.canonical(new + y + v)
                            if sg:
                                out[label][key] += sig * sg * a * b * coef * d
    return out


def bracket(l, r):
    if l[0] == r[0] == "c":
        return
    i, a = Q.label_vector(l, True)
    j, b = Q.label_vector(r, True)
    if (i, j) not in Q.BR:
        return
    o, c = Q.BR[i, j]
    if "c" in [l[0], r[0]]:
        u, d = Q.DUAL[o]
        return "c" + u, F(a * b * c) / d
    return "b" + o, F(a * b * c)


@lru_cache(None)
def pairs(u, v):
    """Single join on the first chart, retaining powers through two."""
    col = bracket(u[0], v[0])
    if not col:
        return []
    name, weight = col
    i, j = u[1:]
    k, l = v[1:]
    out = defaultdict(F)
    for a, b in product(range(i + 1), range(k + 1)):
        front = (
            (-1) ** a
            * comb(a + b, a)
            * factorial(i)
            * factorial(k)
            // (factorial(i - a) * factorial(k - b))
        )
        for t in range(4 + a + b):
            r, s = i - a + j + t, k - b + l
            beta = F(factorial(r) * factorial(s), factorial(r + s + 1))
            out[t - a - b - 1] += (-2) * weight * front * beta / factorial(t)
    return [(power, (name, i + k + 1 + power, j + l + 1), c) for power, c in out.items() if c]


def calculate(n, left, right):
    """n disjoint one-loop joins on unordered matchings."""
    assert n in (0, 1, 2)
    acc = defaultdict(F)
    for (l, a), (r, b) in product(left.items(), right.items()):
        for idx in combinations(range(len(l)), n):
            for jdx in permutations(range(len(r)), n):
                choices = [pairs(l[i], r[j]) for i, j in zip(idx, jdx)]
                if n == 2:
                    assert all(e >= -2 for block in choices for e, _, _ in block)
                if not all(choices):
                    continue
                u = tuple(x for i, x in enumerate(l) if i not in idx)
                v = tuple(x for i, x in enumerate(r) if i not in jdx)
                moved = [i for pair in zip(idx, [len(l) + j for j in jdx]) for i in pair]
                order = moved + [i for i in range(len(l) + len(r)) if i not in moved]
                odd = [i for i in order if (l + r)[i][0][0] == "c"]
                sign = (-1) ** sum(x > y for i, x in enumerate(odd) for y in odd[i + 1 :])
                for z in product(*choices):
                    t = -sum(m[0] for m in z)
                    if t < 0:
                        continue
                    coeff = a * b * sign
                    for _, _, d in z:
                        coeff *= d
                    for y, d in translate(u, t):
                        word, sg = Q.canonical(tuple(m[1] for m in z) + y + v)
                        if sg:
                            acc[word] += sg * coeff * d
    return {w: c for w, c in acc.items() if c}


def q(n, z):
    out = Q.plus(((-2) ** n, Q.fan(n, z)))
    Q.validate(out)
    return out


def products():
    x, m, n = [Q.read_polynomial(a) for a in json.loads((Q.HERE / "x.json").read_text())]
    p0 = calculate(0, x, x)
    a1 = Q.plus((1, calculate(0, x, m)), (1, calculate(0, m, x)))
    b1 = project_scalar(calculate(1, x, x))
    p1 = Q.plus((1, a1), (1, b1))
    print("one", len(p0), len(a1), len(b1), len(p1), flush=True)
    assert not Q.plus((1, q(0, p1)), (1, q(1, p0)))
    a2 = Q.plus((1, calculate(0, x, n)), (1, calculate(0, m, m)), (1, calculate(0, n, x)))
    b2 = project_scalar(Q.plus((1, calculate(1, x, m)), (1, calculate(1, m, x))))
    c2 = project_scalar(calculate(2, x, x))
    p2 = Q.plus((1, a2), (1, b2), (1, c2))
    print("two", len(a2), len(b2), len(c2), len(p2), flush=True)
    vals = [dot(forms[b], p) for b, p in zip((4, 3, 2, 2, 2), (p0, p1, a2, b2, c2))]
    print("known", vals, sum(vals), flush=True)
    residual = Q.plus((-1, q(0, p2)), (-1, q(1, p1)), (-1, q(2, p0)))
    print("needed", len(residual), flush=True)
    return vals, residual, (p0, p1, a2, b2, c2)


def unknown_join(left, right):
    result = defaultdict(lambda: defaultdict(F))
    for (l, a), (r, b) in product(left.items(), right.items()):
        for i, u in enumerate(l):
            for j, v in enumerate(r):
                c = bracket(u[0], v[0])
                if not c:
                    continue
                name, w = c
                h = u[1] + v[1] + 1
                k = u[2] + v[2] + 1
                sg = (-1) ** (
                    (int(u[0][0] == "c") * sum(x[0][0] == "c" for x in l[:i]))
                    + (int(v[0][0] == "c") * sum(x[0][0] == "c" for x in l + r[:j]))
                )
                for t in range(h + 1):
                    label = ((u[0][0], *u[1:]), (v[0][0], *v[1:]), t)
                    for y, d in translate(l[:i] + l[i + 1 :], t):
                        key, s = Q.canonical(((name, h - t, k),) + y + r[:j] + r[j + 1 :])
                        if s:
                            result[label][key] += sg * s * a * b * w * d
    return result


def support(basis, parts):
    p0, p1, a2, b2, c2 = parts
    x, m, _ = [Q.read_polynomial(a) for a in json.loads((Q.HERE / "x.json").read_text())]
    a1 = Q.plus((1, calculate(0, x, m)), (1, calculate(0, m, x)))
    w1 = list(filter(bool, map(project_scalar, unknown_join(x, x).values()))) + [a1]
    w2 = basis + [a2, b2, c2]

    def rank(bb):
        return solve(bb, [F(0)] * len(bb))[1]

    assert rank(w1) == rank(w1 + [p1]) == 6
    assert rank(w2) == 21
    for z in w1:
        assert not Q.rotation(z, 0) and not Q.rotation(z, 1)
        assert all(Q.grade(w) == (6, 6, 4) and len(w) == 7 for w in z)
    # Encode the two residuals in one row. Their word lengths are different.
    cols = [Q.plus((1, q(0, z)), (1, q(1, z))) for z in w1] + [q(0, z) for z in w2]
    fs = [dot(forms[3], z) for z in w1] + [dot(forms[2], z) for z in w2]
    residual = Q.plus((-1, q(1, p0)), (-1, q(2, p0)))
    row, n = solve(cols, fs)
    assert n == rank(cols + [residual]) == 27 and len(row) == 19
    assert dot(forms[4], p0) + dot(row, residual) == F(3, 4)
    print("first and second dimensions, joint rank, joint test terms", 6, 21, n, len(row))
    # Stress test. Give the joins on corrected inputs independent shapes.
    # A rank increase in the augmented map means that some direction in
    # the kernel changes the value even at fixed P0.
    other = [
        p
        for left, right in ((x, m), (m, x))
        for raw in unknown_join(left, right).values()
        if (p := project_scalar(raw))
    ]
    assert rank(other) == rank(other + [b2]) == 24
    extended = w2 + other
    assert rank(extended) == 41
    wide = cols + [q(0, z) for z in other]
    values = fs + [dot(forms[2], z) for z in other]
    # The empty word tags a new coordinate distinct from all ghost words.
    augmented = [Q.plus((1, z), (v, {(): 1})) for z, v in zip(wide, values, strict=True)]
    assert rank(wide) == 38 and rank(augmented) == 39
    print("independent corrected joins, second dimension, joint and augmented ranks", 41, 38, 39)
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    vals, residual, parts = products()
    assert vals == [F(13, 18), 0, F(-7, 36), 0, F(-1, 36)]
    cols = []
    fs = []
    basis = []
    for p in candidates().values():
        z = project_scalar(p)
        if not z:
            continue
        assert not Q.rotation(z, 0) and not Q.rotation(z, 1)
        assert all(Q.grade(w) == (6, 6, 4) and len(w) == 6 for w in z)
        cols.append(q(0, z))
        fs.append(dot(forms[2], z))
        basis.append(z)
    dual, rank = solve(cols, fs)
    size = solve(basis, [F(0)] * len(cols))[1]
    print("nonempty columns, dimension, tree rank, test terms", len(cols), size, rank, len(dual))
    assert size == rank == 18 and len(dual) == 10
    assert solve(cols + [residual], [F(0)] * (len(cols) + 1))[1] == rank
    correction = dot(dual, residual)
    assert correction == F(1, 4)
    total = sum(vals) + correction
    assert total == F(3, 4)
    print("missing term, total, doubled-X square", correction, total, 4 * total)
    row = support(basis, parts)
    if args.output:
        args.output.write_text(json.dumps(Q.terms(row), indent=1) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()

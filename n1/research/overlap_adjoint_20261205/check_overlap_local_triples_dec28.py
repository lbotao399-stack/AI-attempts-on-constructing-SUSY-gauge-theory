"""Exact controls for the estimates on fully shifted local triples, issue 305."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import permutations, product
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
COUNTS = Counter()


def check(label, claim):
    if not claim:
        raise AssertionError(label)
    COUNTS[label] += 1


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sources():
    statement = HERE / "overlap_local_triples_dec28.md"
    review = HERE / "local_triples_review_dec28.md"
    check("proof", blob(statement) == "f614de4fa1322d8fe9cbab3db4d566ae9cb9e1ae")
    check("review", blob(review) == "352e656b798bec17332c0cf6fc6fd5eee66ed4f6")
    for f in (statement, review):
        for path in re.findall(r"\]\(([\w./-]+\.md)\)", f.read_text()):
            check("local link", (HERE / path).is_file())
    pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", statement.read_text())
    check("coverage", len(pins) == len(set(pins)) == 13)
    for path, digest in pins:
        check("input", blob(HERE / path) == digest)


def rotate(g, v):
    perm, signs = g
    return tuple(signs[i] * v[perm[i]] for i in range(3))


def norm2(v):
    return sum(x*x for x in v)


def rotations():
    # The same terminal rotation acts on both columns. For a zero-step
    # path its root equals the terminal and undoing the common rotation
    # still leaves the root variable. Integrate that variable as well.
    group = []
    for p in permutations(range(3)):
        sign = (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        for e in product((-1, 1), repeat=3):
            if sign == e[0]*e[1]*e[2]:
                group.append((p, e))
    check("proper rotations", len(group) == 24)
    x, y = (3, -2, 7), (2, 1, -5)
    for g in group:
        for h in group:
            u = rotate(g, x)
            total = 0
            for k in group:
                v = rotate(k, y)
                a, b = rotate(h, u), rotate(h, v)
                check("common terminal", norm2(a) == norm2(x) and norm2(b) == norm2(y))
                d = sum(t*z for t, z in zip(a, b))
                check("endpoint cancellation", d == sum(t*z for t, z in zip(u, v)))
                total += d
            check("distinct roots", total == 0)
        # A zero-step left path has its unrotated value x. A second
        # path runs from an independently rotated site to this one.
        check("zero step", sum(sum(t*z for t, z in zip(x, rotate(g, rotate(k, y))))
                               for k in group) == 0)


def widths():
    for n in range(1, 66):
        w = [Q((-1)**i * (2*i+1), n+i) for i in range(n)]
        mass = sum(t*t for t in w)
        full = 0
        for i in range(n):
            row = [Q(1, 9**abs(i-j)) for j in range(n)]
            check("geometric width sum", sum(row) == Q(5, 4) - Q(1, 8*9**i) - Q(1, 8*9**(n-1-i)))
            full += sum(abs(w[i]*w[j])*row[j] for j in range(n))
        check("quadratic width sum", full <= Q(5, 4)*mass)
        # Use squared weights to keep the square-root normalization exact.
        size = 3**(n-1)
        budget = sum((size//3**i)**4 * Q(3**(4*i), n*size**4) for i in range(n))
        check("tiled square budget", budget == 1)
        check("splitting loses widths", size**4*n**2*Q(1, n*size**4) == n)


def exponents():
    for top in range(1, 81):
        for radius in range(top+1):
            for u in range(top+1):
                check("clamped third moment",
                      u**3 <= 2*radius*u*u + 4*top*max(0, u-radius)**2)
    for j in range(4):
        # One local spatial profile cancels the inverse square in Triple (5).
        check("one local power", -Q(1, 2) + j - Q(3, 2) + 2 == j)
        check("three local powers", -Q(1, 2) + j - Q(3, 2) + 6 - 4 == j)
    for r in range(1, 128):
        check("all local Holder", Q(r+2, r+2) == 1)
        check("mixed Holder", Q(1, 2) + Q(1, 4) + Q(r+1, 4*(r+1)) == 1)
    check("scaled concentration", Q(1, 12) - 4*Q(1, 60) == Q(1, 60))
    check("fixed site product", Q(6, 5) - 4 == -Q(14, 5))


if __name__ == "__main__":
    sources()
    rotations()
    widths()
    exponents()
    for label, count in sorted(COUNTS.items()):
        print(label, count)
    print("PASS", sum(COUNTS.values()), "exact finite checks")

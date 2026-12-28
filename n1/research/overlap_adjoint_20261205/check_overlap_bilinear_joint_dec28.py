"""Finite signed bilinear, shared-color and power checks. No analytic certification."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import re
import runpy

HERE = Path(__file__).resolve().parent
COUNTS = Counter()


def check(k, h):
    if not h:
        raise AssertionError(k)
    COUNTS[k] += 1


def blob(path):
    b = path.read_bytes()
    return sha1(b"blob %d\0" % len(b) + b).hexdigest()


def sources():
    for name, count, digest, review, rev in (
        ("passive", 23, "f691370b7b9ed6e540bd48b4253ef42057ee31d1",
         "af166c4de06fa9b7d9f4967ec22266cf8afce4c4", "27f6508fe806c29d30df9b17aee013c925defa6c"),
        ("hits", 20, "ddcc7c65c616d259855051aeb62691a4af065641",
         "768627c2ab8c09d4e4e3633ff870c4629337e241", "f901c90bc8046b2a751b2a4a2cd90219fefb2ae2"),
        ("joint", 17, "7c04dd58c40a81de20f0d494fdc2285eda1a163e",
         "8f6d39d9a9035560c0a6affa893cc63daa8c2af5", "dec9254d42b60de5b52d01f10b6d07303c062abc"),
    ):
        p = HERE / f"overlap_bilinear_{name}_dec28.md"
        r = HERE / f"bilinear_{name}_review_dec28.md"
        check("proof", digest == blob(p))
        check("review", review == blob(r) and digest in r.read_text() and rev in r.read_text())
        for file in p, r:
            for link in re.findall(r"\]\(([\w./-]+\.md)\)", file.read_text()):
                check("link", (HERE / link).is_file())
        pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", p.read_text())
        check("coverage", len(pins) == len(set(pins)) == count)
        for link, h in pins:
            check("input", blob(HERE / link) == h)


def gaussian():
    # Two disjoint marks. Use two two-dimensional charge blocks. The Dirac
    # form itself can mix all four slots, or be singular, including zero.
    path = HERE / "check_overlap_bilinear_measured_contact_dec27.py"
    check("gaussian donor", blob(path) == "24677c297b586731da133f7ea1e1eef5cac3fdef")
    alg = runpy.run_path(str(path))
    quad, mat, swap, col, sub, integ, d, mul, add, exp, scale = (
        alg[k] for k in ("quadratic", "mul", "transpose", "combine", "substitute",
                         "integrate", "derivative", "times", "plus", "exponential", "scaled"))
    rng = Random(30528)
    one = alg["IDENTITY"][4]
    gen = [{1 << i: Q(1)} for i in range(14)]
    x, xi, eta, theta = gen[:4], gen[4:8], gen[8:10], gen[10:]
    ranks = set()
    nonzero = Counter()
    for trial in range(9):
        u, v = Q(-2 - trial, 3), Q(1 + trial, 2)
        ci = [[0, u, 0, 0], [-u, 0, 0, 0], [0, 0, 0, v], [0, 0, -v, 0]]
        s = alg["skew"](rng, 4, trial % 3)
        ranks.add(alg["rank"](s))
        f = alg["random_matrix"](rng, 4, 4)
        r = col(swap(alg["random_matrix"](rng, 2, 4)), eta)
        fd = mat(f, mat(ci, s))
        eq = col(swap(f), xi)
        k = col(ci, [add(i, j) for i, j in zip(eq, r)])
        density = quad(x, s, x, True)
        actual = exp(add(add(density, quad(xi, fd, x)), quad(r, one, x)))
        phi = integ(exp(add(density, quad(theta, one, x))), 4)
        phi = mul(exp(scale(-1, quad(theta, ci, theta, True))), phi)
        phi = {m >> 10: t for m, t in phi.items()}
        outside = exp(add(add(quad(col(swap(fd), xi), ci, eq, True),
                              quad(eq, ci, r)), quad(r, ci, r, True)))

        def shifted(w, i, j):
            # A positive double and both signed single hits.
            h = add(d(d(w, j), i), mul(k[i], d(w, j)))
            return add(add(h, mul(k[j], d(w, i)), -1), mul(mul(k[i], k[j]), w))

        for order in permutations(((0, 1), (2, 3))):
            for signs in product((0, 1), repeat=2):
                lhs, rhs = actual, phi
                for step, ((i, j), reverse) in enumerate(zip(order, signs), 1):
                    if reverse:
                        i, j = j, i
                    lhs = mul(add(mul(x[i], x[j]), {0: ci[i][j]}), lhs)
                    rhs = shifted(rhs, i, j)
                    left = integ(lhs, 4)
                    right = mul(outside, sub(rhs, 4, r))
                    check("two centered marks", left == right)
                    nonzero[alg["rank"](s), step] += int(bool(left))
        # The two-equation slot is the congruence on the actual source rows.
        e = col(ci, eq)
        for i, j in combinations(range(4), 2):
            b = [[int((l, h) == (i, j))-int((l, h) == (j, i)) for h in range(4)] for l in range(4)]
            direct = mat(mat(f, mat(mat(swap(ci), b), ci)), swap(f))
            check("positive double", mul(e[i], e[j]) == quad(xi, direct, xi, True))
    check("singular and regular", ranks == {0, 2, 4})
    for r, step in product(ranks, (1, 2)):
        check("nonvacuous at each rank", nonzero[r, step] > 0)


def removals():
    path = HERE / "check_overlap_local_pairs_dec28.py"
    check("exterior donor", blob(path) == "0c2e395cc971142912b9d05364e60e373cb9851d")
    alg = runpy.run_path(str(path))
    add, mul, exp, scale = (alg[k] for k in ("add", "mul", "exp_even", "scale"))
    for seed in range(5):
        ids = list(range(16))
        Random(305 + seed).shuffle(ids)
        # Pairs of private adjacent-in-the-word generators model commuting
        # square-zero bilinear sources. Physical, ordinary and output are odd.
        marks = [ids[2*i:2*i+2] for i in range(3)]
        eq = ids[6:13]
        phys, ordinary, out = ids[13:]
        def word(indices, c=1):
            w = {0: c}
            for i in indices:
                w = mul(w, {1 << i: 1})
            return w
        labels = [add(*(word(tag+[i, j], (i+1)*(j+1)+l)
                       for i, j in combinations(eq, 2))) for l, tag in enumerate(marks)]
        mixed = add(*(word([i, ordinary], i+1) for i in eq))
        old = add(*(word([phys, i, j, k], i+j-k) for i, j, k in combinations(eq, 3)))
        y = add({0: 1}, word([out, ordinary]), word([out, phys]), word([out, eq[1]]))
        all_terms = add(mixed, old, *labels)
        check("multiple removals", bool(mul(labels[0], mul(labels[1], labels[2]))))
        check("old incidence", bool(mul(old, labels[2])) and bool(mul(mixed, labels[0])))
        for sign in (-1, 1):
            base = mul(exp(scale(add(mixed, old), sign)), y)
            for order in permutations(range(3)):
                lhs = base
                for i in order:
                    check("same mark", not mul(labels[i], labels[i]))
                    check("shuffle", mul(labels[i], lhs) == mul(lhs, labels[i]))
                    lhs = add(lhs, scale(mul(labels[i], lhs), sign))
                check("ordered subsets", lhs == mul(exp(scale(all_terms, sign)), y))
                check("two-sided inverse", mul(exp(scale(all_terms, -sign)), lhs) == y)


def shared_colors():
    # The proper signed permutations reproduce the first three
    # fundamental-Haar adjoint moments. Do not use them at order four.
    def vol(t):
        if len(set(t)) < 3:
            return 0
        return (-1)**sum(i > j for i, j in combinations(t, 2))
    group = [tuple(tuple(s[i] * int(p[i] == j) for j in range(3)) for i in range(3))
             for p in permutations(range(3)) for s in product((-1, 1), repeat=3)
             if vol(p)*s[0]*s[1]*s[2] == 1]
    check("rotation group", len(set(group)) == 24)
    for n in (1, 2, 3):
        for indices in product(range(3), repeat=2*n):
            rows, cols = indices[:n], indices[n:]
            def entry(R):
                x = 1
                for i, j in zip(rows, cols):
                    x *= R[i][j]
                return x
            expected = (0 if n == 1 else Q(len(set(rows)) == len(set(cols)) == 1, 3)
                        if n == 2 else Q(vol(rows)*vol(cols), 6))
            check("one Haar read", Q(sum(map(entry, group)), 24) == expected)
    for r in group:
        for tail in group:
            def compose(a, b):
                return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b))
                             for row in a)
            check("nested cancellation", compose(compose(r, tail), tuple(zip(*tail))) == r)
    # A repeated measurement and contact cannot be averaged on two copies.
    for i, j in product(range(3), repeat=2):
        readings = [R[i][j] for R in group]
        check("shared link", Q(sum(x*x for x in readings), 24) == Q(1, 3)
              and Q(sum(readings)**2, 24**2) == 0)


def powers():
    for steps in range(1, 65):
        for stop in range(steps+1):
            h = steps-stop
            check("local single", -5*steps+h == -4*steps-stop)
            check("centered double", -4*steps+h == -3*steps-stop)
            check("passive at weight three", -steps+h == -stop)
            for cycles in range(2, 16):
                check("small cycle", Q(5*cycles, 2)-4-Q(cycles-1, 4)
                      == Q(9*cycles-15, 4) >= Q(3, 4))
    for old, new, sub in product(range(8), repeat=3):
        check("full root count", Q(3*old, 2)-Q(3*old, 2)-2*new-3*sub == -2*new-3*sub)
        check("local complement", Q(3*(old+new), 2)-Q(3*(old+new), 2)-Q(2, 15) == -Q(2, 15))
    # Each old cubic is untouched, a transported double, a transported
    # triple or a mixed triple. Count the actual three possible positions.
    for rows in product(((0, 0), (0, 2), (0, 3), (1, 2)), repeat=5):
        i = sum(x for x, _ in rows)
        for selected in product((0, 1), repeat=5):
            k = 2*sum(selected)+sum(y for _, y in rows)
            check("remaining partners", k-2*sum(selected) >= 2*i)
            check("distinct mixed triples", i <= sum(x+y == 3 for x, y in rows) <= 5)


if __name__ == "__main__":
    for test in (sources, gaussian, removals, shared_colors, powers):
        test()
    for k, v in sorted(COUNTS.items()):
        print(k, v)
    print("PASS", sum(COUNTS.values()), "finite checks")

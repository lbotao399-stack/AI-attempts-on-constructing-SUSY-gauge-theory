"""Exact finite checks for the two scalar subtractions. No uniform estimates."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, product
from math import factorial
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
COUNTS = Counter()


def check(key, claim):
    if not claim:
        raise AssertionError(key)
    COUNTS[key] += 1


def blob(file):
    data = file.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sources():
    for name, n, p, r in (
        ("local_pairs", 19, "5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3",
         "a9b8ca847e508fd7128bd1592a77267e1797f3ac"),
        ("local_pair_graph", 21, "d4a822ddc90f02618319e2c82b346e1d887d2099",
         "2540a6973a9b5f33b91346be9d7505dde89e8bd9"),
    ):
        proof = HERE / f"overlap_{name}_dec28.md"
        review = HERE / f"{name}_review_dec28.md"
        check("proof", blob(proof) == p)
        check("review", blob(review) == r and p in review.read_text())
        for f in (proof, review):
            for path in re.findall(r"\]\(([\w./-]+\.md)\)", f.read_text()):
                check("link", (HERE / path).is_file())
        pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", proof.read_text())
        check("coverage", len(pins) == len(set(pins)) == n)
        for path, h in pins:
            check("input", blob(HERE / path) == h)


def powers():
    for k, h, j in product(range(10), repeat=3):
        n = h+j
        if not k+n:
            continue
        check("linear", Q(1 if (k+n) % 2 else 2, 2) <= Q(k+n, 2))
        first = Q(k-3*h-5*j, 2)
        if k <= 1 and n:
            check("anchor", first + Q(k+n, 2) == k-n-j)
            if (k+n) % 2 == 0:
                total = k-n-j+max(0, 4-Q(k+n, 2))
                if n+k == 2:
                    if k:
                        check("physical pair", total == 3-j)
                    else:
                        check("elementary pair", total == 1-j)
                else:
                    check("higher scalars", total <= -j)
        for u, v in product(range(k+1), range(n+1)):
            check("disjoint join", min(u, v) + min(k-u, n-v) <= min(k, n))
        for i in range(j//2+1):
            check("ordinary pairs", -j+i <= -((j+1)//2))
    for j in (0, 1):
        for i in range(5-j):
            for e in range(11):
                scale = Q(e, 10)
                # Pair extraction. Degree i for ordinary is in the running
                # units, for equation in the original fine units.
                check("local order", -j + 3*scale-i*(scale if j else 1) <= 3-j-i)
                check("physical residual", -1-j <= -j-scale)
                for f in range(11):
                    check("cross pair", (scale-Q(f, 10))/2-1-j <= -Q(1, 2)-j)
    for j, b, J, v, z in product(range(6), repeat=5):
        # v unselected singleton charges on z all-elementary increments.
        if v <= z:
            check("odd charges", Q(v+b-5*J, 2)-z-j+j//2 <=
                  Q(b-5*J, 2)-(j+1)//2)
    for k in range(51):
        p = k % 2
        # Exponents of i, including the final phase and output crossings.
        check("graded exponential", (k + k*(k-1) + p + 2*k*p) % 4 == 0)
        check("left adjoint", (-1 + 2*p + 1-p-p) % 4 == 0)


def mul(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            if not i & j:
                swaps = sum((j & ((1 << k)-1)).bit_count()
                            for k in range(i.bit_length()) if (i >> k) & 1)
                out[i | j] += (-1)**swaps*x*y
    return {i: x for i, x in out.items() if x}


def add(*args):
    out = Counter()
    for a in args:
        out.update(a)
    return {i: x for i, x in out.items() if x}


def scale(a, x):
    return {i: x*y for i, y in a.items() if x*y}


def exp_even(a):
    check("nilpotent", all(i and not i.bit_count() % 2 for i in a))
    power = out = {0: 1}
    for k in range(1, 2+max((i.bit_length() for i in a), default=0)//2):
        power = mul(power, a)
        out = add(out, scale(power, Q(1, factorial(k))))
    check("termination", not power)
    return out


def exterior():
    # Labels 0,1 physical, 2,3 equation, 4,5 ordinary and 6,7 output.
    for seed in range(1, 12):
        def val(i):
            return (seed*(3*i+2)+i*i) % 17 - 8

        S = {i: val(i) for i in range(1, 64) if not i.bit_count() % 2}
        T = {i: val(i+1) for i in range(1, 256) if not i.bit_count() % 2}
        T.update({0: 1, 12: -S[12]})
        Y = mul(exp_even(S), T)
        check("vacuum equation", Y.get(12, 0) == 0)
        P, B = {}, {}
        for i, j in combinations(range(6), 2):
            w = (1 << i) | (1 << j)
            check("vacuum reading", Y.get(w, 0) == T[w] + S[w])
            if i < 2 <= j:
                P[w] = Y.get(w, 0)
            if 2 <= i < 4 <= j:
                B[w] = Y.get(w, 0)
        minus = scale(add(P, B), -1)
        E = exp_even(minus)
        check("factorization", mul(E, Y) == mul(exp_even(add(S, minus)), T))
        check("inverse", mul(exp_even(add(P, B)), mul(E, Y)) == Y)
        check("subtracted readings", all(not mul(E, Y).get(i) for i in minus))
        # The scalar matching can be split into internal and crossing
        # pairs, even for nonconsecutive letters of distinct components.
        for cut in range(1, 32):
            inside = {i: x for i, x in minus.items() if i & cut in (0, i)}
            across = {i: x for i, x in minus.items() if i not in inside}
            check("cross matching", E == mul(exp_even(inside), exp_even(across)))
        no_ordinary = {i: x for i, x in mul(E, Y).items() if not i & 48}
        defect = add(mul(exp_even(scale(P, -1)), Y),
                     scale(mul(exp_even(B), no_ordinary), -1))
        check("residual support", all(i & 48 for i in defect))


def hierarchy():
    # One-dimensional periodic centered blocks. Retain all three ancestors
    # even when two labels have been removed by a numerical subtraction.
    base, N, D, D1 = 21, 3, 5, 1
    side = base*3**N
    indices = (0, 1, 2)
    levels = range(N+1)

    def dist(s, u, v):
        length = base*3**s
        return min((u-v) % length, (v-u) % length)

    def path(x):
        return tuple(((x+3**(N-s)//2)//3**(N-s)) % (base*3**s) for s in levels)

    paths = [path(x) for x in range(side)]
    sub = defaultdict(list)
    for x, row in enumerate(paths):
        for s, u in enumerate(row):
            sub[s, u].append(x)
    outcomes = Counter()
    for seed, coarse in enumerate(((0, 1, 6), (6, 7, 0), (6, 6, 7),
                                  (0, -1, 2), (-5, -6, 7), (10, -10, -9),
                                  (2, 3, 8), (1, 1, 1), (0, 0, 6))):
        shift = 7*seed
        window = paths[shift]
        domains = [sub[0, (u+window[0]) % base] for u in coarse]
        records = Counter()
        signed = Counter()
        for xyz in product(*domains):
            active = set(indices)
            cells = []
            history = []
            failure = False
            for s in levels:
                sites = {i: paths[xyz[i]][s] for i in active}
                unseen = set(active)
                parts = []
                while unseen:
                    block = {unseen.pop()}
                    while more := {i for i in unseen
                                   if any(dist(s, sites[i], sites[k]) <= D1 for k in block)}:
                        unseen -= more
                        block |= more
                    parts.append(tuple(sorted(block)))
                eligible = [c for c in parts if all(dist(s, sites[i], window[s]) > D for i in c)]
                check("failure persists", not failure or bool(eligible))
                if s == N:
                    release = parts
                    status = "T"
                elif eligible:
                    # One test of a union, with shared flags.
                    union = {(sites[i]+v) % (base*3**s)
                             for c in eligible for i in c for v in (-1, 0, 1)}
                    failure = any((u+seed*2+s) % 11 == 6 for u in union)
                    release = [] if failure else eligible
                    status = "F" if failure else "S"
                else:
                    release = []
                    status = "W"
                history.append(status)
                outcomes[status] += 1
                for c in release:
                    cells.append((s, tuple((i, sites[i]) for i in c)))
                    active.difference_update(c)
                if not active:
                    break
                if status != "F":
                    check("last parents", all(dist(s, sites[i], window[s]) <= D+3*D1
                                              for i in active))
            check("exhaustion", not active)
            record = tuple(cells), tuple(history)
            records[record] += 1
            x, y, z = xyz
            # A signed, nonfactorized numerical pair, and its complementary row.
            signed[record] += ((3*x-y)**2-7*x*y+1)*(-1)**(x+z)*(z+1)
        for (cells, history), count in records.items():
            cuts = {i: (s, u) for s, c in cells for i, u in c}
            check("whole descendants", count == 3**sum(N-s for s, _ in cuts.values()))
            check("success count", history.count("S") <= 3)
            check("failure runs", sum(f == "F" and (not k or history[k-1] != "F")
                                     for k, f in enumerate(history)) <= history.count("S")+1)
            for (s, c), (r, d) in combinations(cells, 2):
                for (_, u), (_, v) in product(c, d):
                    w = paths[sub[r, v][0]][s]
                    check("crossing", r >= s and dist(s, u, w) > D1)
                    outcomes["unequal"] += int(s != r)
            inside = sum(((3*x-y)**2-7*x*y+1)*(-1)**x
                         for x, y in product(sub[cuts[0]], sub[cuts[1]]))
            outside = sum((-1)**z*(z+1) for z in sub[cuts[2]])
            check("dummy roots", signed[cells, history] == inside*outside)
        check("profile total", sum(records.values()) == 3**(3*N))
    check("nonvacuity", all(outcomes[k] for k in ("W", "T", "F", "S", "unequal")))


def separated():
    for selected in combinations(range(19), 3):
        if min(y-x for x, y in combinations(selected, 2)) < 5:
            continue
        for block in range(19):
            check("one charge", sum(abs(block-x) <= 2 for x in selected) <= 1)


if __name__ == "__main__":
    sources()
    powers()
    exterior()
    hierarchy()
    separated()
    for key, count in sorted(COUNTS.items()):
        print(key, count)
    print("PASS", sum(COUNTS.values()), "finite checks")

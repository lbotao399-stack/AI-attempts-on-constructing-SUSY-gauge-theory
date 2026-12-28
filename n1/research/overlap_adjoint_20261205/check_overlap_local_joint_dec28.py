"""Exact finite checks on stopped group weights, contact inverses and mixed hits."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
COUNTS = Counter()


def check(key, assertion):
    if not assertion:
        raise AssertionError(key)
    COUNTS[key] += 1


def blob(file):
    data = file.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sources():
    for stem, count, p, r in (
        ("local_groups", 11, "1e74e69ee5cb73bd6d1e0c0e6728190636b4dada",
         "90449718a66364d196f66784b4f1c3c6ab8a2b83"),
        ("local_contact_inverse", 17, "28e779ee52c51cc72137d4a8a29db88c6a46b362",
         "5416a809651626ac077dec879e47c432d322d7aa"),
        ("local_transported", 20, "ef06d7ab614f1104b8ceb37e93e42dcb9bf0f373",
         "12d0bc2338f5072aa4b219138a43d2c5f0f9b8d1"),
        ("local_joint", 19, "1d0902d1b2df13be0324f647422cad232dafd3db",
         "a2521612d8d7860200a923874f8aeca74aac53b7"),
    ):
        proof = HERE / f"overlap_{stem}_dec28.md"
        review = HERE / f"{stem}_review_dec28.md"
        check("proof", blob(proof) == p)
        check("review", blob(review) == r and p in review.read_text())
        for file in proof, review:
            for path in re.findall(r"\]\(([\w./-]+\.md)\)", file.read_text()):
                check("link", (HERE / path).is_file())
        pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*",
                          proof.read_text())
        check("coverage", len(pins) == len(set(pins)) == count)
        for path, h in pins:
            check("input", blob(HERE / path) == h)


def weights():
    # Each of four blocks is near exactly one group or none.
    # At a tie the first block pays. A terminal hit stops immediately.
    for who in product(range(4), repeat=4):
        for when in product(range(1, 5), repeat=4):
            payers = []
            stops = []
            for g in range(1, 4):
                slots = [idx for idx, owner in enumerate(who) if owner == g]
                if slots:
                    j = max(slots, key=when.__getitem__)
                    payers.append(j)
                    stop = when[j]
                    check("finest", all(when[k] <= stop for k in slots))
                else:
                    stop = 0
                stops.append(stop)
            check("separate payers", len(set(payers)) == len(payers))
            # The two readings have complementary odd bits. A frozen
            # weight contributes once at its own level in the two readings.
            for mask in (0, 1, 3, 5, 6, 7):
                exps = [sum(3*(4-s) for g, s in enumerate(stops)
                            if reading >> g & 1) for reading in (mask, 7 ^ mask)]
                check("opposite readings", Q(sum(exps), 2) == Q(3*(12-sum(stops)), 2))
    for stops in product(range(5), repeat=3):
        for r in range(5):
            def charge(bits):
                return sum(3*(4-s) for g, s in enumerate(stops) if s >= r and bits >> g & 1)
            c = tuple(map(charge, range(8)))
            for i, j in product(range(8), repeat=2):
                check("frozen weights", c[i ^ j] <= c[i]+c[j])
    for n in range(1, 19):
        for j in range(n+1):
            for e in range(41):
                s = Q(e, 40)
                left = -n-j-s*n/2+Q(3, 2)*(s-1)
                right = -Q(3, 2)-j+s-1+(-1-s/2)*(n-1)
                check("block payment", left == right <= -Q(3, 2)-j)
                check("passive growth", -1-Q(3*n, 2)-j+(1-s)*(1+Q(n, 2))
                      == -n-j-s*(1+Q(n, 2)))
                if n % 2 == 0:
                    check("passive number", -n-j+s*(3-Q(n, 2)) <= -j)


def family():
    # Two physical, six local equations, one ordinary, a transported
    # variable and an output slot. Each matching indexes its own arbitrary
    # passive coefficient family, including previously made contacts.
    for seed in range(4):
        order = [(i*(2+seed)+seed) % 11 for i in range(11)]
        U, X = order[:2], order[2:8]
        eta = order[8]
        pairs = list(product(U, X))
        matchings = [frozenset()]
        for n in (1, 2):
            matchings.extend(frozenset(zip(rows, partners))
                             for rows in combinations(U, n) for partners in permutations(X, n))

        def word(labels, c=1):
            v = {0: c}
            for i in labels:
                v = mul(v, {1 << i: 1})
            return v

        def restrict(a, j):
            used = sum(1 << i for p in j for i in p)
            return {m: x for m, x in a.items() if not m & used and x}

        def val(k):
            return (k*k+seed*k+5*k+3*seed) % 13 - 6 or 1

        y = {j: restrict({i: val(i+idx) for i in range(2048)
                          if i.bit_count() % 2 == 0 and (i == 0 or (i+idx) % 9 == 0)}, j)
             for idx, j in enumerate(matchings)}
        P = add(*(word(p, val(k+1)) for k, p in enumerate(pairs+list(product(U, [eta])))))
        B = add(*(word([i, eta], val(i+1)) for i in X))
        T = add(*(word([j, *a], val(sum(a)+2*j)) for j in U for a in combinations(X, 3)))
        # All six labels may occur in two numerical triples.
        check("quartic split", len([j for j in matchings if len(j) == 2]) == 30)
        check("nonempty square", bool(mul(T, T)))
        E = exp_even(add(P, B, T))
        F = exp_even(scale(add(P, B, T), -1))
        check("scalar inverse", mul(E, F) == {0: 1} == mul(F, E))
        check("pair and triple split", E == mul(mul(exp_even(P), exp_even(B)), exp_even(T)))

        def numerical(z, e):
            return {j: mul(restrict(e, j), c) for j, c in z.items()}

        def transform(z, sign):
            out = {}
            for j in matchings:
                terms = []
                for k in matchings:
                    if j <= k:
                        fresh = k - j
                        labels = [i for p in sorted(fresh) for i in p]
                        term = mul(word(labels, sign**len(fresh)), z[k])
                        check("pair order", term == mul(z[k], word(labels, sign**len(fresh))))
                        terms.append(term)
                out[j] = add(*terms)
            return out

        for sign in (-1, 1):
            first = transform(y, sign)
            check("nontrivial insertion", first[frozenset()] != y[frozenset()])
            second = transform(first, -sign)
            for j in matchings:
                check("matching inverse", second[j] == y[j])
            e, f = (F, E) if sign < 0 else (E, F)
            sub = numerical(first, e)
            check("pair commutation", sub == transform(numerical(y, e), sign))
            check("complete inverse", transform(numerical(sub, f), -sign) == y)


def components():
    # Units are quarter powers of the spacing. An ordinary terminal
    # costs 10, equation direct 6, output 16 or 20. Each small cycle
    # is counted once at 16 plus one per remaining vertex.
    def partitions(n, low=2):
        if not n:
            yield ()
        for s in range(low, n+1):
            for tail in partitions(n-s, s):
                yield (s, *tail)

    bad = set()
    for kind in ("ordinary", "double", "triple"):
        for n in range(17):
            if kind == "ordinary" and not n:
                continue
            for free in range(n+1):
                for cycles in partitions(n-free):
                    lost = free + sum(16+s-1 for s in cycles)
                    # One direct equation at most, none at a multiple.
                    for eq in range(1+int(kind == "ordinary")):
                        for out in range(n-eq+1):
                            cost = (10*n-4*eq+6*out-lost
                                    - {"ordinary": 2, "double": 6, "triple": 0}[kind])
                            if cost < int(n > 0):
                                bad.add((kind, n, cost))
                                check("exceptional cycles", not free and not out and
                                      all(s == 2 for s in cycles))
                                for k in (1, 3):
                                    residual = k-eq+n-eq if kind == "ordinary" else 1+n
                                    check("separated parity", residual > 0 and residual % 2 == 1)
                                cost += 6
                            check("component payment", cost >= int(n > 0))
    check("exceptions", bad == {("ordinary", 2, -3), ("ordinary", 4, 0),
                                ("double", 0, -6), ("double", 2, -3), ("double", 4, 0)})
    for p in range(51):
        check("complement", Q(p*3, 2)-Q(p*3, 2)-Q(2, 15) == -Q(2, 15))
        check("short", Q(3*p, 2)-Q(7*p, 4) == -Q(p, 4))


def records():
    # 0 stands for a residual letter. 1 and 2 are the two local
    # columns. 3 and 4 are the transported equation and ordinary.
    # The coefficient uses the original mixed-slot signs.
    groups = []
    for row in product(range(5), repeat=3):
        slots = [i for i, v in enumerate(row) if v]
        paths = [i for i in slots if row[i] >= 3]
        local = [i for i in slots if row[i] < 3]
        check("path record", set(slots) == set(paths).union(local)
              and not set(paths).intersection(local))
        if not paths:
            continue
        w = {0: 1}
        for x in slots:
            w = mul(w, {(1 << x) | (8 << x): 1})
        for x in range(3):
            if x not in slots:
                w = mul(w, {1 << x: 1})
        expected = (-1)**sum(2-x for x in slots)
        check("slot signs", list(w.values()) == [expected])
        if len(slots) < 2:
            continue
        groups.append(row)
    groups.append((0, 0, 0))
    retained = Counter()
    for i, j in product(groups, repeat=2):
        hit = i+j
        nl = hit.count(1)
        no = hit.count(2)
        nr = hit.count(3)
        r = 2 - int(not any(i)) - int(not any(j))
        p = sum(row.count(0) == 1 for row in (i, j))
        path_cost = sum(3 if z % 2 else 5 for z in hit if z)
        check("record root count", path_cost-9*r == -3*p+2*(no+hit.count(4)))
        if no or hit.count(4) or any(sum(x >= 3 for x in row) == 1 for row in (i, j)):
            continue
        check("mixed triples", all(1 not in row or sorted(row) == [1, 3, 3]
                                    for row in (i, j)))
        check("partner requirement", 2*nl <= nr and nl <= r-p)
        retained[nl] += 1
    # Allowed at each row are the empty row, three choices for a
    # transported double, a pure triple and three placements of one local.
    check("surviving labels", retained == {0: 25, 1: 30, 2: 9})


if __name__ == "__main__":
    path = HERE / "check_overlap_local_pairs_dec28.py"
    check("algebra donor", blob(path) == "0c2e395cc971142912b9d05364e60e373cb9851d")
    helper = runpy.run_path(str(path))
    mul, add, scale, exp_even = (helper[k] for k in ("mul", "add", "scale", "exp_even"))
    sources()
    weights()
    family()
    components()
    records()
    for key, n in sorted(COUNTS.items()):
        print(key, n)
    print("PASS", sum(COUNTS.values()), "finite checks")

"""Finite controls for the simultaneous cubic comparisons in #305."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha1
from itertools import permutations, product
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
BASE = "c39759e0eb7bb72e81b526037492e26dd45146b7"
PINS = {
    "overlap_cubic_count": "754ab821fb82ba63845a55dbcbf29566f809fd5d",
    "overlap_cubic_projection": "4c37fdd332e5340d13ac04b75fa64ee323406e7e",
    "overlap_cubic_short": "e44c2132bbd31df088fb26b9d04b30f0141cb7b9",
    "overlap_cubic_orbit": "b17b16feab336ea2023bc5fdf9f78f0fa0f3100e",
    "overlap_cubic_passage": "af52ab3b401a56e53af33e5457dde214489bd8ca",
    "overlap_cubic_contacts": "40131377a7273332bb1858c04c5c6b6e4044d1d0",
    "cubic_first_review": "7dd5e4e36866c42891709f8cbb7791ab0bb0d5d1",
    "cubic_orbit_review": "14621ee115be2c9fc3ae34216c471c75e6cd04eb",
    "cubic_passage_review": "2b8ca747a4a4b7e003b2f87d94a43e83fbdd0dad",
}
COUNTS = Counter()


def check(key, claim):
    if not claim:
        raise AssertionError(key)
    COUNTS[key] += 1


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sources():
    links = set()
    for stem, pin in PINS.items():
        f = HERE / (stem + "_dec28.md")
        check("source", blob(f) == pin)
        data = f.read_text(encoding="utf-8")
        review = stem.endswith("_review")
        who = "/root/folded_review" if review else "/root"
        check("attribution", data.rstrip().endswith(who + " under Li Botao."))
        check("displays", data.splitlines().count("$$") % 2 == 0)
        for link in re.findall(r"\]\(([\w./-]+\.md)\)", data):
            check("local link", (HERE / link).is_file())
        if review:
            check("scope", "ACCEPT" in data)
            continue
        check("inputs", BASE in data and "693327be07b624cd7c98344da10f6c6bab533fbb" in data)
        for link, value in re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", data):
            check("local pin", blob(HERE / link) == value)
            links.add(link)
    check("coverage", len(links) == 53 and COUNTS["local pin"] == 92)


def sign(seq):
    if len(set(seq)) < len(seq):
        return 0
    return (-1)**sum(x > y for i, x in enumerate(seq) for y in seq[i+1:])


def moments():
    # Exact low tensor moments of the orientation-preserving signed permutations.
    axes = range(3)
    rotations = [(p, s) for p in permutations(axes) for s in product((-1, 1), repeat=3)
                 if s[0]*s[1]*s[2] == sign(p)]
    check("group order", len(rotations) == 24)
    for n in (1, 2, 3):
        entries = defaultdict(int)
        for p, s in rotations:
            for v in product(axes, repeat=n):
                u = tuple(p[i] for i in v)
                z = 1
                for i in v:
                    z *= s[i]
                entries[u, v] += z
        for u in product(axes, repeat=n):
            for v in product(axes, repeat=n):
                if n == 3:
                    expected = Q(sign(u)*sign(v), 6)
                elif n == 2:
                    expected = Q(int(u[0] == u[1] and v[0] == v[1]), 3)
                else:
                    expected = Q(0)
                check("adjoint tensors", Q(entries[u, v], 24) == expected)
    for axis in axes:
        for pos in axes:
            check("metric into volume",
                  sum(sign(tuple(axis if i == pos else x for i in axes)) for x in axes) == 0)


def incidence():
    # A site with 0/1/2/3 equation hits is counted by its actual assignment.
    for n in (1, 2, 3):
        odd = defaultdict(int)
        for slots in product((0, 1, 2), repeat=3*n):  # untouched, ordinary, equation
            counts = tuple(slots[3*i:3*i+3].count(2) for i in range(n))
            chosen = tuple(i for i, m in enumerate(counts) if m >= 2)
            check("unique list", bool(chosen) == (max(counts) >= 2))
            if chosen:
                odd[len(chosen)] += 1
        # Per occurrence there are 3 choices of the two hits times 2 other
        # states for the free slot, or one triple, giving 7 out of 27.
        check("complement", sum(odd.values()) == 27**n-20**n)
    for n in (3, 6, 7):
        for order in permutations(range(n)):
            for p in (2, 3):
                left = [j for j in order if j < p]
                right = [j for j in order if j >= p]
                local = sign(left)*sign(right)
                cross = sum(j >= p and k < p for i, j in enumerate(order) for k in order[i+1:])
                check("odd shuffle", local*(-1)**cross == sign(order))
    for r in range(9):
        for l in range(min(1, 2*r)+1):
            number = 1 + 2*r - 2*l
            check("odd residual", number > 0 and number % 2 == 1)
            cost = Q(-3, 2)+Q(3*r, 4)
            check("small pairs", cost + Q(3, 2) == Q(3*r, 4))
            check("without parity", r <= 2 or cost >= Q(1, 4))
    for s in range(2, 23):
        cost = Q(5*s, 2) - 4 - Q(s-1, 4)
        check("cycle", cost == Q(9*s-15, 4) and cost >= (3 if s >= 3 else Q(3, 4)))
    for p in range(1, 13):
        check("two shifts", (2*Q(3, 2)-Q(1, 2)-4)*p == -Q(3*p, 2))
        check("three shifts", (3*Q(3, 2)-Q(1, 2)-4)*p == 0)
        check("short saving", Q(7*p, 4)-Q(3*p, 2)-Q(1, 20) >= Q(1, 5))


def subcell():
    # Integer ternary time runs. Spatial positions at the start of a time
    # run with place d are the three endpoint coordinates rounded down to d.
    M = 3**24
    p, small, cell = M//3, 3**6, 3**12
    t = p+1
    check("outer face passes", min(t, M-t) > 10*small)
    check("outside clearance fails", p//3 + 1 > 20*3**16)
    check("time residue catches", t % cell <= 10*small)
    for e in (8, 12, 16, 20):
        small = 3**(e//4)
        cell = small*small
        if cell <= 20*small:
            continue
        for t in range(10*small, cell-10*small):
            for back in (3*small, 3*small+1, 4*small-1, 4*small):
                v = t-back
                d = 1
                while v < t // (3*d) * (3*d):
                    d *= 3
                check("digit interval", t//(3*d)*(3*d) <= v < t//d*d)
                check("digit place", small <= d < cell and d % small == 0)
                for x in (0, t, cell-1, -t, 2*cell+4):
                    z = x//d*d
                    check("subcell and residue", z % small == 0 and x//cell == z//cell)


def orbits():
    for L in (3, 5):
        for h in (L, L*3, L*9):
            for m in (3, 9, 15):
                size = m*h
                f = [(u**3-2*u+11) % 13 for u in range(size)]
                for first in range(L):
                    for x in range(m):
                        for residue in range(first, h, L):
                            for z in range(m):
                                v = (x+z) % m
                                check("periodic test", f[residue+h*z] ==
                                      f[(v*h+residue-h*x) % size])
                for r in (1, 3, 9, 27):
                    check("root divisor", Q(h**4*r**4*m, (r*size)**4) == Q(1, m**3))
    # Signed expansion with overlapping supports. Only disjoint placements survive.
    for n in range(3, 14):
        f = [i*i % 5 for i in range(n)]
        g = [(2*i+1) % 7 for i in range(n)]
        a = [[(-1)**u*((u+2*i) % 7) for i in range(n)] for u in range(n)]
        b = [[(-1)**i*((3*u+i) % 11) for i in range(n)] for u in range(n)]
        for length in (0, 1, 2):
            allowed = [(i, j) for i in range(n) for j in range(n)
                       if min((i-j) % n, (j-i) % n) > length]
            direct = sum(f[u]*g[v]*a[u][i]*b[v][j]
                         for u, v in product(range(n), repeat=2) for i, j in allowed)
            left = [sum(f[u]*a[u][i] for u in range(n)) for i in range(n)]
            right = [sum(g[v]*b[v][j] for v in range(n)) for j in range(n)]
            check("signed packing", direct == sum(left[i]*right[j] for i, j in allowed))

def passage():
    for groups in range(1, 6):
        for counts in product(range(1, 5), repeat=groups):
            for first in product((0, 1), repeat=groups):
                p = sum(m % 2 for m in counts)
                second = [(m-z) % 2 for m, z in zip(counts, first)]
                check("two readings", sum(first)+sum(second) >= p)
        for initial in product((0, 1), repeat=groups):
            p = sum(initial)
            for flips in product(range(4), repeat=groups):
                j = sum(flips)
                left = sum((m+n) % 2 for m, n in zip(initial, flips))
                check("local parity", left >= max(0, p-j))
                check("column saving", 4*j+3*left >= 3*p+j)
    eps = Q(1, 10**9)
    check("column rate", Q(5, 2)-Q(1, 10) > 2)
    check("bond", (3-2*eps)/32-2*eps > Q(1, 16))
    check("local", Q(1, 2)-Q(3, 32)-2*eps > Q(1, 16))
    check("segments", Q(1, 5)+1 < Q(4, 3))
    check("short cover", Q(4, 3)-Q(2, 5) == Q(14, 15) < 1)
    check("thresholds", Q(1, 100) < Q(1, 40) < Q(1, 20) < Q(1, 12) <
          Q(1, 10) < Q(1, 5) < Q(1, 2))
    check("descendant", Q(1, 2)-Q(7, 5) == -Q(9, 10))
    check("geometric mean", Q(1, 2)-Q(7, 10) == -Q(1, 5))
    for layers in range(1, 13):
        for flags in product((0, 1), repeat=layers):
            coeff = [int(not z and all(flags[:i])) for i, z in enumerate(flags)]
            check("first success", sum(coeff)+int(all(flags)) == 1)


if __name__ == "__main__":
    sources()
    moments()
    incidence()
    subcell()
    orbits()
    passage()
    print(dict(sorted(COUNTS.items())))
    print("PASS", sum(COUNTS.values()), "exact finite checks in", len(COUNTS), "groups")

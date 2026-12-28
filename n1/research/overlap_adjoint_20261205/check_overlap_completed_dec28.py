"""Exact finite tests for the designated source and the terminal color rotation.

These checks do not establish any infinite-volume or analytic bound.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
COUNT = Counter()


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    COUNT[name] += 1


def blob(p):
    b = p.read_bytes()
    return sha1(b"blob %d\0" % len(b) + b).hexdigest()


def inputs():
    for name, n, revision, proof, receipt in (
        ("centered", 12, "03dc20255910a1c78fa128c71eb5be8e3b9f642d",
         "fd7c8717c107e304efd44ab1954b0f9909ca03cc", "81d3b227dccef00379b2865fcc5ff44c61588e93"),
        ("forest", 19, "0af250c04a246ef9162a590376eb2877b672ac6b",
         "662224b72c0a9c638e19117d4f50bffc18bae78c", "5af7b395dbca1cccd08ed8d2ad49dcaa0ff91c38"),
        ("designated", 23, "25fc933ad69f564d1a39527ba9f96fa98c44683f",
         "d6ff61d0e6aea0ba98b254749cbf60b75dc095aa", "cf4e2768ecf2ff389bedd3dcb0869895c306439c"),
    ):
        p = HERE / f"overlap_completed_{name}_dec28.md"
        r = HERE / f"completed_{name}_review_dec28.md"
        check("proof", blob(p) == proof)
        check("review", blob(r) == receipt and revision in r.read_text() and proof in r.read_text())
        for f in p, r:
            for link in re.findall(r"\]\(([\w./-]+\.md)(?:#[^)]*)?\)", f.read_text()):
                check("link", (HERE / link).is_file())
        pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", p.read_text())
        check("coverage", len(pins) == len(set(pins)) == n)
        for path, h in pins:
            check("source", blob(HERE / path) == h)


def designated():
    src = HERE / "check_overlap_local_ward_dec28.py"
    check("source", blob(src) == "bcca577c2b8c037aa8b67d5a5cada10fe7998168")
    alg = runpy.run_path(str(src))
    add, scale, wedge, subsets = (alg[k] for k in ("add", "scale", "wedge", "subsets"))
    # 0..2 physical, 3..5 transported equations, 6 local equation,
    # 7 and 8 ordinary, 9 and 10 output. Polarizations are independent.
    e = [{(i,): 1} for i in range(11)]
    one = {(): 1}
    paths = (3, 4, 5)
    labels = paths + (6, 7, 8)
    scalar = wedge(*(add(one, scale(3*i-2*j, wedge(e[i], e[j])))
                     for i in labels for j in (7, 8) if i < j))
    out = wedge(*(add(one, scale((i-2)**(j-8), wedge(e[i], e[j])))
                  for i in labels for j in (9, 10)))
    # A nonscalar characteristic with both remaining ordinary and output letters.
    # Compare a finite exponential to independent slot-by-slot assignments.
    for size in (1, 3):
        slots = tuple(range(size))
        field = add(*({w: 2+sum(w)} for w in subsets(slots+(7, 8, 9, 10)) if len(w) % 2 == 0))
        shift = {(i, j): (j-2)**i for i in slots for j in labels}
        plain = {w: c for w, c in shift.items() if w[1] not in paths}

        def extract(x):
            return {w[size:]: c for w, c in x.items() if w[:size] == slots}

        def active(poly):
            f = one
            for n in range(size, 0, -1):
                f = add(one, scale(Q(1, n), wedge(poly, f)))
            return extract(wedge(f, field, out))

        full, free = active(shift), active(plain)
        pieces = [Counter() for _ in range(4)]
        for k in range(1, size+1):
            for marked in combinations(slots, k):
                for image in permutations(paths, k):
                    rows = []
                    for i in slots:
                        if i in marked:
                            j = image[marked.index(i)]
                            rows.append({(i, j): shift[i, j]})
                        else:
                            rows.append(add(one, {w: c for w, c in plain.items() if w[0] == i}))
                    pieces[k].update(extract(wedge(*rows, field, out)))
            check("live direct order", bool(add(pieces[k])))
        direct = add(*pieces)
        check("exact slot signs", full == add(free, direct))

        def selected(f, required):
            return {w: c for w, c in f.items() if required.issubset(w)}

        # Take the complete requested list, including all partial extractions
        # where the designated set occurs and with all output coordinates.
        for L in map(set, subsets(labels)):
            allowed = {w: c for w, c in scalar.items() if L.isdisjoint(w)}
            lhs = wedge(scalar, selected(full, L))
            d = selected(wedge(allowed, direct), L)
            y0 = selected(wedge(allowed, free), L)
            check("scalar restriction", lhs == selected(wedge(allowed, full), L))
            check("direct subtraction", lhs == add(y0, d))
            if L:
                check("zero scalar sector", not selected(allowed, L))
            # Carry the physical source on the left. A second removal on
            # a fixed direct record vanishes, including the passive term.
            physical = e[0]
            numbers = add(scale(37, wedge(physical, e[6])), scale(29, wedge(physical, e[7])))
            response = scale(-11, wedge(physical, e[6], e[9], e[10]))
            inverse = add(numbers, response)
            check("no second removal", not wedge(inverse, physical, d))
            check("one physical inverse", wedge(add(one, inverse),
                  add(one, scale(-1, inverse))) == one)
            coeff = add(selected(wedge(allowed, out), L), wedge(physical, lhs))
            check("complement signs", wedge(add(one, inverse), wedge(add(one, scale(-1, inverse)),
                  coeff)) == coeff)


def powers():
    # All decompositions into deleted vertices and directed cycles.
    costs = [{Q(0)}]
    for m in range(1, 32):
        choices = {Q(3, 8)+x for x in costs[m-1]}
        for s in range(2, m+1):
            choices.update(Q(s+1, 4)+x for x in costs[m-s])
        costs.append(choices)
        bound = (None, Q(3, 8), Q(3, 4), Q(1))[m] if m <= 3 else Q(5, 4)
        check("deletion or cycle", min(choices) >= bound)
        for price in choices:
            for k in range(min(3, m)+1):
                raw = k+Q(1, 2)-price
                if k:
                    check("growth", raw <= (None, Q(9, 8), Q(7, 4), Q(5, 2))[k])
                if m >= 2:
                    check("Taylor power", raw-k <= -Q(1, 4))
                else:
                    check("active local residual", raw-k-Q(2, 15) == -Q(1, 120))
                    check("local hit or output", raw-k-Q(3, 2) < 0)
    for n in range(1, 30):
        if n % 2 == 0:
            check("pure equation block", (-2 if n == 2 else -n+max(0, 4-Q(n, 2))) <= -2)
            check("passive scalar", -n+max(0, 3-Q(n, 2)) <= 0)
        for j in range(n+1):
            for s in map(lambda t: Q(t, 16), range(17)):
                check("passive cost", -1-Q(3*n, 2)-j+(1-s)*(1+Q(n, 2))
                      == -n-j-s*(1+Q(n, 2)))
                check("nonempty nonscalar", -n-j-s*n/2 <= -1-j)
    for s in range(1, 12):
        for r in range(s+1, 24):
            for jump in range(1, r-s+1):
                # Logarithmic powers for the r-th term of the telescope.
                check("nested propagation", 4*(r-s)-Q(7, 2)*(r-s)+Q(r, 2)-(r-jump)
                      == jump-Q(s, 2))
                for stop in range(1, s+1):
                    check("distance stop", Q(s, 2)-stop+Q(7, 5)*(stop-s) <= -Q(s, 2))


def jets():
    for k in range(1, 4):
        for power in range(10):
            for center, step in product(range(-4, 5), repeat=2):
                v, delta = Q(center, 3), Q(step, 27)
                terms = [comb(power, i)*v**(power-i)*delta**i for i in range(power+1)]
                residue = sum(comb(power, i)*v**(power-i)*delta**(i-k)
                              for i in range(k, power+1))
                check("exact Taylor remainder", (v+delta)**power-sum(terms[:k]) == delta**k*residue)
    # The admitted fixed row can defeat a site envelope at every large depth.
    a = Q(1, 32)
    mass = noise = Q(0)
    for j in range(1, 81):
        a /= 3
        value = 1/(j*a*a)
        mass += a**4*value**2
        noise += a**5*value**2
        check("two budgets", mass < 2 and noise < Q(1, 16))
        check("no site envelope", value >= 3**j)
        for h in (1, 3, 9, 81):
            check("actual cell entry", a**2*value/h**2 == (a/h)**2*value)


def geometry():
    for height in (1, 2):
        n = 3**height
        for v in product(range(n), repeat=4):
            x = v
            for k in range(height):
                width = 3**(k+1)
                y = tuple(i-i % width for i in x)
                check("complete parent", y == tuple(i-i % width for i in v))
                if x != y:
                    check("strict descent", sum(y) < sum(x))
                x = y
            check("one root", x == (0, 0, 0, 0))
    # Test axial extensions from an upper vertex on translated cells,
    # allowing a winding around the antiperiodic seam.
    for n in (3, 9, 27, 81):
        for offset in range(n):
            for length, sign in product(range(2*n+1), (-1, 1)):
                start, end = offset, offset+sign*length
                cell = (end-offset)//n
                if cell == 0:
                    jumps = []
                    x, u = end, 3
                    while u <= n:
                        p = x-(x-offset) % u
                        jumps.append((p, x))
                        x, u = p, 3*u
                    bonds = [b for i, j in reversed(jumps) for b in range(i, j)]
                    check("same cell path", bonds == list(range(start, end)))
                else:
                    check("different cell", 0 < abs(cell) <= 2)
                seam = sum(i % (3*n) == 3*n-1 for i in range(min(end, start), max(end, start)))
                check("spin lift", (-1)**seam == (-1)**abs(end//(3*n)-start//(3*n)))
    for b in range(7):
        for data in product(range(5), repeat=b):
            # Log widths with ties and midpoints of consecutive intervals.
            exps = [Q(1, 10)+Q(2*i+int(i % 2), 20*(b+1)) for i in data]
            gap = Q(1, 10*(b+1))
            grid = [Q(1, 10)+j*gap for j in range(b+1)]
            alpha = next(x for x in grid if all(t <= x or t >= x+gap for t in exps))
            for x in exps:
                if x <= alpha:
                    check("cross range", all(4*x-2*x-2*y <= -2*gap
                                              for y in exps if y >= alpha+gap))
            check("long edge margin", alpha+gap/2 > alpha > Q(1, 100))


def adjoint():
    # Binary tetrahedral subgroup of SU(2). Quaternions are twice their
    # unit values. Choose two abstract edges sharing an actual first bond.
    group = list(product((-1, 1), repeat=4))
    group.extend(tuple(2*t*int(i == j) for i in range(4)) for j in range(4) for t in (-1, 1))
    index = {q: i for i, q in enumerate(group)}

    def multiply(p, q):
        a, b, c, d = p
        w, x, y, z = q
        u = (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y, a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)
        check("exact product", all(t % 2 == 0 for t in u))
        return index[tuple(t//2 for t in u)]

    mul = [[multiply(p, q) for q in group] for p in group]
    inv = [index[a, -b, -c, -d] for a, b, c, d in group]
    elements = range(len(group))
    pure = [index[tuple(2*int(i == j) for i in range(4))] for j in (1, 2, 3)]
    col = [[group[mul[mul[g][p]][inv[g]]][1:] for p in pure] for g in elements]
    check("noncommuting rotations", col[mul[0][1]] != col[mul[1][0]])
    common, b, c = 1, 5, 11
    parent = mul[common][b], mul[common][c]
    for star in (True, False):
        laws = {}
        for root, left, right in product(elements, repeat=3):
            first = mul[mul[root][parent[0]]][inv[left]]
            second = mul[mul[root if star else left][parent[1]]][inv[right]]
            key = first, second
            laws.setdefault(key, []).append(right)
            check("inverse traversal", mul[second][inv[second]] == index[2, 0, 0, 0])
            if star:
                for mid in (0, 4, 9):
                    a = mul[mul[root][common]][inv[mid]]
                    check("shared actual bond", mul[a][mul[mul[mid][b]][inv[left]]] == first
                          and mul[a][mul[mul[mid][c]][inv[right]]] == second)
        check("full transformed list", len(laws) == len(group)**2)
        for g in laws.values():
            check("free root at terminal", sorted(g) == list(elements))
            for i, j in product(range(3), repeat=2):
                check("zero conditional adjoint", sum(col[x][i][j] for x in g) == 0)


if __name__ == "__main__":
    for f in (inputs, designated, powers, jets, geometry, adjoint):
        f()
    for title, total in sorted(COUNT.items()):
        print(title, total)
    print("PASS", sum(COUNT.values()), "finite checks")

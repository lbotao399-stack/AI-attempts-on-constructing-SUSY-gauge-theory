"""Finite identities for the independent clover in a designated coefficient.

No bound over the regulator or the infinite hierarchy is inferred here.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
COUNT = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNT[label] += 1


def blob(path):
    b = path.read_bytes()
    return sha1(b"blob %d\0" % len(b) + b).hexdigest()


def sources():
    path = HERE / "overlap_completed_curvature_dec28.md"
    check("proof", blob(path) == "7d10592356da699c89551b909406a988027e417d")
    pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", path.read_text())
    check("reference count", len(pins) == len(set(pins)) == 26)
    for name, proof, digest in (
        ("completed_curvature", "ec51ee37e9375a5cb5cad6f2d0b449501baf0ef9",
         "32e8b0f0c9b093e9893862e2aa383f3b9a477572"),
        ("defect_scope", "e89eeef9609691f08712f230a8374309d93a3a13",
         "dca61e9d597c0050925ceed1f18a357a49c139bc"),
    ):
        f = HERE / f"{name}_review_dec28.md"
        check("signed review", blob(f) == digest and proof in f.read_text())
        for link in re.findall(r"\]\(([\w./-]+\.(?:md|py|json))(?:#[^)]*)?\)", f.read_text()):
            check("review link", (HERE / link).is_file())
    for filename, expected in pins:
        check("source", blob(HERE / filename) == expected)


def color():
    # Signed permutations of determinant one have the adjoint first
    # and second moments. Keep one leg linear in the fermion color.
    axes = range(3)
    group = []
    for p in permutations(axes):
        sign = (-1)**sum(p[i] > p[j] for i, j in combinations(axes, 2))
        group += [(p, s) for s in product((-1, 1), repeat=3) if prod(s) == sign]
    check("adjoint design", len(group) == 24)

    def act(g, x):
        return tuple(g[1][i]*x[g[0][i]] for i in axes)

    for clover in [(1, 0, 0), (0, 2, 0), (0, 0, -3), (11, -7, 5)]:
        for k in axes:
            fermion = tuple(int(j == k) for j in axes)
            second = Counter()
            for g in group:
                u, v = act(g, clover), act(g, fermion)
                for i, j in product(axes, repeat=2):
                    second[i, j] += u[i]*v[j]
            for (p, s), (r, t) in product(group, repeat=2):
                for i, j in product(axes, repeat=2):
                    connector = s[i]*t[j]*int(p[i] == r[j])
                    check("terminal contraction", 3*s[i]*t[j]*second[p[i], r[j]]
                          == len(group)*connector*clover[k])
            for i in axes:
                check("private traversal", sum(act(g, fermion)[i] for g in group) == 0)

    # The two site weights and the two half powers. Work at square
    # rational spacings. Include the original seam character.
    for u, v, seam, order in product(range(1, 9), range(1, 11), (-1, 1), (0, 1)):
        root = Q(1, u)
        a, g = root**2, Q(v, 13)
        f, z, h, t = Q(-7, 3), Q(11, 5), Q(4, 7), Q(9, 13)
        ordinary = a**2*root*seam
        equation = a**2/root*seam
        d = g*root*z/(h*t)
        prefactor = (2*z*ordinary if not order else z*a*equation)/(h*t)
        check("relative factor two", prefactor*f == (2-order)*d*a**2*seam*f/g)
        for w in (ordinary, equation):
            check("local price", (a**2*f/g)*w/3 == a**2/3*(w*f/g))


def spin():
    # Nonzero entries are powers of i mod 4. Rows and columns are
    # indexed by two bits. Use an exact Euclidean Clifford realization.
    I = tuple((i, 0) for i in range(4))

    def mul(a, b):
        return tuple((b[j][0], (s+b[j][1]) % 4) for j, s in a)

    def transpose(a):
        return tuple(sorted((j, i, s) for i, (j, s) in enumerate(a)))

    def tr(a):
        return tuple((i, s) for _, i, s in transpose(a))

    def minus(a):
        return tuple((i, (s+2) % 4) for i, s in a)

    gamma = [tuple((i ^ 2, 0) for i in range(4)),
             tuple((i ^ 2, 3-(i & 2)) for i in range(4)),
             tuple((i ^ 1, i & 2) for i in range(4)),
             tuple((i ^ 1, (3+(i & 2)-2*(i & 1)) % 4) for i in range(4))]
    charge = mul(gamma[0], gamma[2])
    check("charge transpose", tr(charge) == minus(charge))
    check("inverse", mul(charge, minus(charge)) == I)
    for a in gamma:
        check("Clifford square", mul(a, a) == I)
        check("charge form", mul(charge, a) == minus(mul(tr(a), charge)))
    chirality = mul(mul(*gamma[:2]), mul(*gamma[2:]))
    for a, b in combinations(gamma, 2):
        plane = mul(a, b)
        check("collect orientations", plane == minus(mul(b, a)))
        check("even chirality", mul(plane, chirality) == mul(chirality, plane))
        for sign in (0, 2):
            active = {i for i, (j, s) in enumerate(chirality) if i == j and s == sign}
            columns = {charge[j][0] for j, _ in plane if j in active}
            check("projected plane rank", len(columns) == 2)


def exterior():
    source = HERE / "check_overlap_local_ward_dec28.py"
    check("exterior source", blob(source) == "bcca577c2b8c037aa8b67d5a5cada10fe7998168")
    alg = runpy.run_path(str(source))
    wedge, add, scale = (alg[k] for k in ("wedge", "add", "scale"))
    # Position zero is U. The other positions are two six-run paths
    # and four local fermionic positions. Pick independent, disjoint
    # even clover indices by removing exactly one from each list.
    one = {(): 1}
    e = [{(i,): 1} for i in range(7)]
    local = range(3, 7)
    comps = [tuple(c) for k in range(7) for c in combinations(range(1, 7), k)]

    def exp2(b):
        return add(one, b, scale(Q(1, 2), wedge(b, b)))

    live = 0
    for marked in comps[1:]:
        b = add(*(scale((i*j+2)**2, wedge(e[i], e[j]))
                  for i in (3, 4) for j in (5, 6) if i not in marked and j not in marked))
        inv, fwd = exp2(scale(-1, b)), exp2(b)
        check("mixed inverse", wedge(inv, fwd) == one)
        for ys in ((13,), (13, 17, 19), (13, 17, 19, 23, 29)):
            for i in ys:
                residual = prod(j+1 for j in ys if j != i)
                q = {c: residual*(sum(c)**2+3*len(c)+1) for c in comps}
                for path in (1, 2):
                    block = scale(i-2*path, wedge(e[0], e[path]))
                    left = wedge(inv, block, q)
                    right = wedge(block, inv, q)
                    check("disjoint complement", left == right)
                    check("one U", not wedge(block, block, q))
                    check("restore mixture", wedge(fwd, right) == wedge(block, q))
                    for c in comps:
                        if path not in c or not set(marked).issubset(c):
                            continue
                        tail = tuple(k for k in c if k != path)
                        expected = ((-1)**c.index(path))*(i-2*path)*q[tail]
                        check("original odd order", wedge(block, {tail: q[tail]})[(0,)+c] == expected)
                        if set(tail).issubset(local) and not set(tail).intersection(marked):
                            check("sole marked end", marked == (path,))
                            live += 1
    check("live diagonal terms", live > 0)


def moments():
    # Taylor differences with no change of elementary argument. Detect
    # the missing first moment at a displaced direct equation slot.
    for h, n, w, j in product(range(1, 12), range(1, 7), range(-5, 6), range(-3, 4)):
        v, x = Q(w, 11), Q(w, 11) + Q(j, 3**h)
        terms = [comb(n, i)*v**(n-i)*(x-v)**i for i in range(n+1)]
        check("Taylor identity", sum(terms) == x**n)
        check("ordinary difference", x**n-terms[0] == sum(terms[1:]))
        check("equation remainder", x**n-terms[0]-terms[1] == sum(terms[2:]))
        if n == 1 and j:
            check("required first moment", terms[1]*3**h == j != 0)
        if not j:
            check("current location", sum(terms[1:]) == 0)
    for m in range(1, 31):
        def price(k):
            return min(Q(3*k, 8), Q(k+1, 4))
        for l in range(m+1):
            exponent = Q(l, 2)+price(m-l)-Q(1, 2)
            check("mixed pair price", exponent >= price(m)-Q(1, 2))
            if m >= 2:
                check("multiple ends", exponent >= Q(1, 4))
    check("active label margin", Q(3, 8)-Q(1, 2)+Q(2, 15) == Q(1, 120))
    for s in range(2, 41):
        check("overcount", 2*s-4 == 0 if s == 2 else 2*s-4 > Q(1, 8))
    for n in range(4, 31):
        M, B = 3**n, 3**(n//4)
        for k in range(n+1):
            h = 3**k
            if h**4 < M**3:
                check("small tree", (h**2)**2 <= M**3)
            else:
                ignored = Q(h**2, M**2)*(Q(B, h)+Q(1, B)+Q(1, h))
                check("large tree", ignored**4 * M <= 5**4)


if __name__ == "__main__":
    for test in (sources, color, spin, exterior, moments):
        test()
    for key, count in sorted(COUNT.items()):
        print(key, count)
    print("PASS", sum(COUNT.values()), "finite checks")

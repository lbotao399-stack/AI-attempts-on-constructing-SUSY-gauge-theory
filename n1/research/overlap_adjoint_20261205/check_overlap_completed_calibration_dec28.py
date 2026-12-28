"""Exact checks on the finite masked deletion and separate calibrations.

These computations concern the coefficients. The limiting estimates in
overlap_completed_calibration_dec28.md require the analytic hypotheses there.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, product
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
COUNT = Counter()


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    COUNT[name] += 1


def blob(path):
    data = path.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def inputs():
    proof = HERE / "overlap_completed_calibration_dec28.md"
    h = "c6cecfe8646bb7ec0c93585b7b1e3e3b778b9154"
    check("proof", blob(proof) == h)
    scope = HERE / "equation_scope_review_dec28.md"
    check("scope", blob(scope) == "744deb5ada43aefe57da583b359eba35b7b49f8c")
    review = HERE / "completed_calibration_review_dec28.md"
    check("review", blob(review) == "57885acea8410c8b3b233c8b6aeb5c13151a337a" and h in review.read_text()
          and "08801ac559651b5af6d749d76dd88552ace73aeb" in review.read_text())
    for f in proof, scope, review:
        for link in re.findall(r"\]\(([\w./-]+\.md)(?:#[^)]*)?\)", f.read_text()):
            check("link", (HERE / link).is_file())
    pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", proof.read_text())
    check("coverage", len(pins) == len(set(pins)) == 23)
    for path, expected in pins:
        check("source", blob(HERE / path) == expected)


def deletion():
    # Expand in independent Grassmann sources. Compare the polarized
    # near coefficient with the deletion on all its remaining subwords.
    alg = HERE / "check_overlap_local_ward_dec28.py"
    check("source", blob(alg) == "bcca577c2b8c037aa8b67d5a5cada10fe7998168")
    exterior = runpy.run_path(str(alg))
    add, scale, wedge = (exterior[k] for k in ("add", "scale", "wedge"))
    one = {(): 1}
    # Distinguished source, three ordinary and two equation variables,
    # followed by three output coordinates.
    u, r0, r1, r2, x0, x1, z0, z1, z2 = [{(i,): 1} for i in range(9)]
    r = (r0, r1, scale(-2, r0), add(r2, r1))
    x = (x0, x1, add(x0, x1), scale(-3, x1))
    z = (z0, z1, z2, add(z0, z2))
    birth = add(scale(7, wedge(r0, r1)), scale(-3, wedge(r1, r2)))
    idx = range(4)

    def skew(i, j):
        return (1 if i < 2 else -1) * (j-i) if i//2 == j//2 else 0

    def form(v, w):
        return add(*(scale(skew(i, j), wedge(v[i], w[j])) for i in idx for j in idx))

    def exp2(poly):
        f = one
        for n in (4, 3, 2, 1):
            f = add(one, scale(Q(1, n), wedge(poly, f)))
        return f

    def plus(v, w):
        return tuple(map(add, v, w))

    # Scalar pairs and common births use the original columns.
    scalar = exp2(add(form(x, r), scale(Q(1, 2), form(r, r)), birth))
    check("live scalar entries", len(scalar) > 1)
    nonzero = 0
    for c, s in ((1, 0), (0, 1), (Q(3, 5), Q(-4, 5)), (Q(5, 13), Q(12, 13))):
        # Both chiral blocks of the centered occupied word. c = 0
        # tests the compulsory top degree with zero vacuum coefficient.
        def d(i, j):
            if i % 2 != j % 2:
                return 0
            return c*c if i//2 == j//2 else c*s*(1 if i < 2 else -1)

        def field(v):
            return add(scale(c*c, one), scale(c*s, wedge(v[0], v[3])),
                       scale(-c*s, wedge(v[1], v[2])), scale(-s*s, wedge(*v)))

        for mask in list(product((0, 1), repeat=4)) + [(Q(1, 5), Q(7, 9), 0, 1)]:
            rm = tuple(map(scale, mask, r))
            xm = tuple(map(scale, mask, x))
            base = wedge(scalar, exp2(form(plus(rm, xm), z)))
            original = wedge(base, field(plus(rm, z)))
            for i in idx:
                row = tuple(scale(int(i == j), u) for j in idx)
                theta = tuple(scale(d(i, j), u) for j in idx)
                direct = wedge(base, add(one, form(theta, plus(xm, rm))),
                               field(plus(theta, plus(rm, z))))
                removed = add(form(row, rm), form(theta, xm),
                              form(row, z), scale(-1, form(theta, z)))
                lhs = {w: v for w, v in direct.items() if w[0:1] == (0,)}
                rhs = wedge(removed, original)
                check("masked deletion", lhs == rhs)
                nonzero += bool(lhs)
                if not any(mask):
                    check("zero end masks keep scalars",
                          original == wedge(scalar, field(z)))
    check("live deletions", nonzero > 100)


def subsets():
    # Enumerate every partial scalar matching. Required labels must
    # remain after every allowed removal, including mixed local pairs.
    def matchings(xs):
        if not xs:
            yield ()
            return
        yield from matchings(xs[1:])
        for j in range(1, len(xs)):
            for r in matchings(xs[1:j] + xs[j+1:]):
                yield ((xs[0], xs[j]),) + r

    for n in range(1, 9):
        labels = tuple(range(n))
        for pairs in matchings(labels):
            remaining = set(labels).difference(*pairs)
            for size in range(1, len(remaining)+1):
                for marked in combinations(remaining, size):
                    check("untouched sector absent", 2*len(pairs) < n)
                    for pair in pairs:
                        check("restricted restoration", set(marked).isdisjoint(pair))
        margin = min(Q(1, 120), Q(1, 100), Q(1, 10*(n+1)))
        check("all positive", margin > 0 and Q(3, 8)-Q(1, 2)+Q(2, 15) == Q(1, 120))


def conversion():
    # Positive central differences, with independent shifted values
    # for both multipliers. The initial derivative uses the center G.
    for g, gp, gm, fp, fm, vp, vm in product((-1, 0, 1, 2), repeat=7):
        left = gp*fp*vp - gm*fm*vm - g*(vp-vm)
        right = -(1-gp*fp)*vp + (1-gm*fm)*vm + (1-g)*(vp-vm)
        check("incident current", left == right)
    for e in product((Q(-1, 5), Q(0), Q(1, 3)), repeat=6):
        q = 1 + sum(e)
        if not q:
            continue
        for h1, h2, completed, z, beta in product((-2, 3), repeat=5):
            r = q*h2-h1
            b1 = Q(z, beta)*completed
            b2 = (r+b1)/q
            change = b1-h1
            check("pure gauge sign", b2-h2 == change/q)
            check("ordered sum", sum(v*change/q for v in e) == (b1-b2)-(h1-h2))
    for alpha1, alpha2, q, z, g, h, j in product((-3, -1, 2), repeat=7):
        beta = alpha1 + Q(alpha2, q)
        lam = Q(alpha2, z*q)
        check("projection", beta*g+lam*j == alpha1*g+alpha2*h+lam*(j-z*(q*h-g)))


if __name__ == "__main__":
    inputs()
    deletion()
    subsets()
    conversion()
    for item in sorted(COUNT):
        print(item, COUNT[item])
    print("total", sum(COUNT.values()))

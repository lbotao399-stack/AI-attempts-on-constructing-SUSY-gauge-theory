"""Rational tests for one local variation, contacts and their finite weights.

The tests use no numerical differentiation and do not verify an
integral estimate, renormalization step or continuum limit.
"""

from collections import Counter
from fractions import Fraction
from hashlib import sha1
from itertools import combinations, permutations, product
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
BASE = "6358d958ed7fe00b5da360548487d2c9ba5e6bc5"
NOTES = ('overlap_local_action_dec29.md', 'overlap_local_differential_dec29.md', 'overlap_local_singleton_dec29.md', 'overlap_local_tangents_dec29.md')
BLOBS = {
    "local_pairs_review_dec28.md": "a9b8ca847e508fd7128bd1592a77267e1797f3ac",
    "overlap_breaking_multiple_cuts_dec28.md": "b2eac653458dbc85b3ea132cec2440ecf4d03118",
    "overlap_breaking_multiple_sites_dec28.md": "75387e15416917a6020e86a828ced895a453cea2",
    "overlap_breaking_rays_graph_dec28.md": "ff60536f019acea0e09020f47f0f534009ff0869",
    "overlap_clover_target_dec23.md": "fe76f85c087579e8a32ea9deabfe34052bbbe72e",
    "overlap_frame_contacts_dec29.md": "8f42c2fb8e6586784c916275c4c47c5a8bcc1a96",
    "overlap_joint_schedule_contacts_dec26.md": "24bc7c181e95df09246f538a18e4f703027665f6",
    "overlap_joint_schedule_local_dec26.md": "b2fa9955f2a05b98345fa2e6112b989148dfae21",
    "overlap_joint_schedule_table_dec26.md": "e740066ac9bbe1c41b68ec70286c9397fefc5486",
    "overlap_joint_schedule_variation_dec26.md": "12bdbf486f0432f8c14c37b4f4e2107536bf0b27",
    "overlap_local_pair_graph_dec28.md": "d4a822ddc90f02618319e2c82b346e1d887d2099",
    "overlap_local_pairs_dec28.md": "5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3",
    "overlap_local_transported_dec28.md": "ef06d7ab614f1104b8ceb37e93e42dcb9bf0f373",
    "overlap_marked_clover_dec29.md": "469c57e93bb9c063db6802c9ac06e4dbb7a154b1",
    "overlap_marked_shift_dec29.md": "eac67e380862a511e810d2f1a3d88c773aae6ff4",
    "overlap_measured_endpoints_dec27.md": "95053738d7184cde5fc35e2dade4b754733fb6aa",
    "overlap_occupied_components_dec24.md": "78e89b5f5123d3c7a9104642d7f2c4751a5217e4",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_slice_target_dec23.md": "ac920b7f11814c6c1ee7133805c94b1ae757c1d0",
    "overlap_spectrum_local_dec25.md": "af006d4f00404d74786b2e850dc0c08e95e4c1a1",
    "overlap_spectrum_moments_dec25.md": "3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8",
    "overlap_tree_compensation_dec29.md": "bdde4318db7ec198bf1a20bff8d3df3245aca2c5",
    "overlap_tree_estimates_dec29.md": "5ec76d727a134f452ecfd854b676cf77ab9a4c61",
    "ward20_current_and_defect.md": "b329e53892664337843c780a5750c964309e57af",
}
COUNTS = Counter()


def check(value, name, context=()):
    if not value:
        raise AssertionError((name, context))
    COUNTS[name] += 1


def pins():
    linked = set()
    for p in (HERE / name for name in NOTES):
        src = p.read_text(encoding="utf-8")
        check(BASE in src, "input revision", p)
        for name in re.findall(r"\]\(([^:)]+?\.md)\)", src):
            if name in NOTES:
                check((HERE / name).is_file(), "internal link", name)
            else:
                linked.add(name)
    check(linked == set(BLOBS), "all linked inputs", linked ^ set(BLOBS))
    for name, expected in BLOBS.items():
        data = (HERE / name).read_bytes()
        check(sha1(b"blob %d\0" % len(data) + data).hexdigest() == expected,
              "input blobs", name)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def cross(x, y):
    return tuple(x[k-2]*y[k-1] - y[k-2]*x[k-1] for k in range(3))


def transpose(a):
    return tuple(zip(*a, strict=True))


def act(a, x):
    return tuple(dot(r, x) for r in a)


def mul(a, b):
    return tuple(act(transpose(b), r) for r in a)


def scale(a, k):
    return tuple(tuple(k*x for x in r) for r in a)



def edges(steps):
    x = [0] * 4
    out = []
    for step in steps:
        i = abs(step) - 1
        if step < 0:
            x[i] -= 1
        out.append((tuple(x), i+1))
        if step > 0:
            x[i] += 1
    check(not any(x), "closed loop")
    return out


def private_bonds():
    counts = Counter()
    fixed = []
    for i, j in combinations(range(1, 5), 2):
        loop = (i, j, -i, -j)
        for k in range(4):
            leaves = edges(loop[k:]+loop[:k])
            counts.update(leaves)
            if k == 0:
                fixed.append(leaves[1])
    check(len(set(fixed)) == 6, "distinct clover bonds")
    for bond in fixed:
        check(counts[bond] == 1, "private positive leaf", bond)
    negative = [set(edges((-1, -i, 1, i))) for i in (2, 3)]
    for i in (0, 1):
        check(len(negative[i] - negative[1-i]) == 3, "private spatial bonds")


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def mult(c, x):
    return tuple(c*a for a in x)


def basis(n, j):
    return tuple(int(i == j) for i in range(n))


def plus(a, b):
    return tuple(add(x, y) for x, y in zip(a, b, strict=True))


def gram():
    # Orthogonal input frame with arbitrary radial and longitudinal parts.
    n = (Fraction(3, 5), Fraction(4, 5), 0)
    m = (Fraction(-4, 5), Fraction(3, 5), 0)
    p = cross(n, m)
    frame = (n, m, p)
    for r, s, t in product((Fraction(1, 99), Fraction(3, 5)), repeat=3):
        a = add(mult(t, n), mult(s, m))
        for i, j in product(range(4), repeat=2):
            du, da = basis(3, i), basis(3, j)
            dn = mult(1/r, add(du, mult(-dot(n, du), n)))
            dw = add(add(da, mult(-dot(n, a), dn)),
                     mult(-dot(n, da)-dot(dn, a), n))
            dm = mult(1/s, add(dw, mult(-dot(m, dw), m)))
            df = (dn, dm, add(cross(dn, m), cross(n, dm)))
            for u, v in product(range(3), repeat=2):
                check(dot(df[u], frame[v])+dot(frame[u], df[v]) == 0,
                      "frame derivative")
            check(add(mult(dot(n, du), n), mult(r, dn)) == du, "first differential")
            check(add(add(mult(dot(n, da)+dot(dn, a), n), mult(t, dn)),
                      add(mult(dot(m, dw), m), mult(s, dm))) == da,
                  "second differential")


def polar():
    # Recover both differentials from XF. Test tangent and positive directions.
    p = tuple(add(mult(Fraction(3, 5), basis(6, i)),
                  mult(Fraction(4, 5), basis(6, i+3))) for i in range(3))
    pt = transpose(p)
    eye = tuple(basis(3, i) for i in range(3))
    check(mul(p, pt) == eye, "row isometry")
    for spectrum in ((1, 1, 1), (1, 2, 3), (Fraction(1, 999), 2, 2)):
        d = tuple(mult(x, row) for x, row in zip(spectrum, eye, strict=True))
        for l, r in product(range(3), range(6)):
            df = tuple(mult(int(i == l), basis(6, r)) for i in range(3))
            b = mul(df, pt)
            a = tuple(tuple(Fraction(b[i][j]-b[j][i], spectrum[i]+spectrum[j])
                            for j in range(3)) for i in range(3))
            tail = plus(df, scale(mul(b, p), -1))
            dp = plus(mul(a, p), tuple(mult(Fraction(1, x), row)
                                      for x, row in zip(spectrum, tail, strict=True)))
            dd = plus(b, scale(mul(d, a), -1))
            check(mul(dp, pt) == a, "polar tangent")
            check(transpose(a) == scale(a, -1), "skew")
            check(dd == transpose(dd), "positive factor differential")
            check(plus(mul(dd, p), mul(d, dp)) == df, "polar reconstruction")


def sign(word):
    return (-1)**sum(x > y for x, y in combinations(word, 2))


def ordered():
    for n in range(1, 8):
        for p in permutations(range(n)):
            # The varied label is deleted. All remaining permutations can
            # include equations, birth partners and output assignments.
            k = p[0]
            reduced = tuple(i-(i > k) for i in p[1:])
            check(sign(p) == (-1)**k * sign(reduced), "deletion shuffle")
            if n % 2 == 0:
                # Exp of a skew pair polynomial has no repeated label.
                # Expand e^B e^-B over a fixed matching in original order.
                q = tuple(zip(p[::2], p[1::2], strict=True))
                coefficient = 0
                for choices in product((0, 1), repeat=len(q)):
                    word = tuple(i for bit in (0, 1) for pair, side in zip(q, choices, strict=True)
                                 if side == bit for i in pair)
                    coefficient += (-1)**sum(choices) * sign(word)
                check(coefficient == 0, "finite inverse")
                check((-1)**(n*(n-1)//2) == (-1)**len(q), "mixed field sign")


def weights():
    f = Fraction
    check(f(2, 3)+f(1, 4)+2*f(1, 24) == 1, "joint Holder")
    check((f(7, 4)-f(3, 2))*f(2, 3) == f(1, 6), "tail exponent")
    check(f(14, 5)/2/2 == f(7, 10), "charged reading")
    for n in range(1, 90):
        for j in range(n+1):
            u = f(3, 2)*(n-j)+f(5, 2)*j
            for raw, growth, cost in ((0, f(n, 2), n+j), (2, 1+f(n, 2), 1+n+j),
                                      (f(7, 2), f(n+1, 2), 3+n+j)):
                check(u+raw-growth == cost, "anchor exponent")
                if (n+int(raw == f(7, 2))) % 2:
                    continue
                if not raw and n == 2 and j < 2:
                    continue
                check(cost-max(0, 4-growth) >= 1, "remaining number", (n, j, raw))
    check(f(7, 2)+f(7, 10)-4 == f(1, 5), "far output")
    check(f(7, 2)-2 == f(3, 2), "near output")
    check(2+f(5, 2)-4 == f(1, 2), "direct half hit")
    check(1+f(5, 2)+1-4 == f(1, 2), "output and residual")
    # a^2 with one equation shift or up to two ordinary partners
    for first, second in product(("equation", "ordinary", "none"), ("ordinary", "none")):
        for left, right in product(("path", "local"), repeat=2):
            cost = f(2)
            paths = 0
            for kind, partner in ((first, left), (second, right)):
                if kind == "none":
                    continue
                cost += f(3, 2) if kind == "equation" else f(5, 2)
                if partner == "path":
                    cost -= 2
                    paths += 1
            if paths:
                check(cost >= f(3, 2), "path hit")
            elif first == "ordinary" or second == "ordinary":
                check(cost-4 >= f(1, 2), "local hit")
            else:
                check(cost in (2, f(7, 2)), "summed singleton")
    for h, k in product([3**i for i in range(14)], repeat=2):
        check(min(h, k)**4 <= h*h*k*k, "reciprocal witnesses")
        check(h**4 <= max(h, k)**2*h*h, "terminal reaches output")
        check(sum(3**i for i in range(1, 14) if 3**i <= min(h, k))*2
              == 3*(min(h, k)-1), "prefix mass")


if __name__ == "__main__":
    pins()
    private_bonds()
    gram()
    polar()
    ordered()
    weights()
    print(dict(sorted(COUNTS.items())))
    print("PASS", sum(COUNTS.values()))

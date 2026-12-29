"""Exact finite regressions for the marked equation insertion in Issue 305.

Sparse exterior arithmetic tests the identities without a fermion inverse.
The source pins, finite signs and moment arithmetic are not estimates on
a sequence of growing lattices.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
INPUT = "1f570e6060a155ef025de5c1c61821738b899b94"
PINS = {
    "full_amputated_susy_contacts_dec07.md": "73708757cad3fc2c050edf3ba5194a867465bc37",
    "marked_clover_review_dec29.md": "a3eb3bd1d5f8d88f8a457b7aadeb9907cf2be32f",
    "overlap_coincident_marks_source_dec26.md": "4a7b02bd999b354ad9bae84ba4b2abece8858b4b",
    "overlap_complete_breaking_dec26.md": "5a929d45142dc5b2042a37236fb186f63c0bc7cb",
    "overlap_completed_calibration_dec28.md": "c6cecfe8646bb7ec0c93585b7b1e3e3b778b9154",
    "overlap_completed_curvature_dec28.md": "7d10592356da699c89551b909406a988027e417d",
    "overlap_completed_designated_dec28.md": "d6ff61d0e6aea0ba98b254749cbf60b75dc095aa",
    "overlap_equation_products_dec28.md": "c4b120b2973f67b1abafc546cf7f96de0f134bde",
    "overlap_gap_ward_measured_dec27.md": "c764b5046916274e977075e67ae988b315510e36",
    "overlap_joint_schedule_contacts_dec26.md": "24bc7c181e95df09246f538a18e4f703027665f6",
    "overlap_joint_schedule_table_dec26.md": "e740066ac9bbe1c41b68ec70286c9397fefc5486",
    "overlap_joint_schedule_variation_dec26.md": "12bdbf486f0432f8c14c37b4f4e2107536bf0b27",
    "overlap_local_ward_curvature_pairs_dec28.md": "d822a111342b8fb3abadd5dc4c1e28337bb57624",
    "overlap_local_ward_curvature_paths_dec28.md": "151334623f3acf48507d995828297f12dbb144bb",
    "overlap_local_ward_limits_dec28.md": "09e40adbad22748f243e378db158a8379f133ea9",
    "overlap_marginal_current_dec27.md": "ded8854379930864d38f6ac3f2b21acf75ce1a54",
    "overlap_marked_action_dec29.md": "40c9600e83c27cd5b4ae3c06609997c85d815ed0",
    "overlap_marked_clover_dec29.md": "469c57e93bb9c063db6802c9ac06e4dbb7a154b1",
    "overlap_marked_transport_dec29.md": "7b07887228391c13993ede273bcf76d724252bdf",
    "overlap_measured_endpoints_dec27.md": "95053738d7184cde5fc35e2dade4b754733fb6aa",
    "overlap_measured_networks_dec27.md": "87fce4392b9473174e14d323c690590e144650d0",
    "overlap_microscopic_marks_passage_dec26.md": "a77fcfe5a7fd0940fa4e20453389234f87b0aa31",
    "overlap_physical_current_line_dec26.md": "033ce6d20691f5d7dcf0cb69eda3142b63755f15",
    "overlap_retained_deletion_dec28.md": "7ca6b569683ff28e9a5744b371f5eec95c9c5f27",
    "overlap_unmasked_paths_dec28.md": "98f06b5d4b49ec73924d374882fc102e2e5a05f1",
    "overlap_variation_incidence_dec27.md": "02ede945f88b2757c5fedf9d1f0454448adda994",
}
COUNT = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNT[label] += 1


def sources():
    for path, pin in PINS.items():
        b = (HERE / path).read_bytes()
        check("input", sha1(b"blob %d\0" % len(b) + b).hexdigest() == pin)
    notes = {"overlap_" + name + "_dec29.md" for name in (
        "marked_match", "marked_shift", "equation_compensation")}
    for path in notes:
        note = (HERE / path).read_text(encoding="utf-8")
        check("revision", INPUT in note)
        for name in re.findall(r"\]\(([\w.-]+\.(?:md|py))(?:#[^)]*)?\)", note):
            check("local link", name in PINS or name in notes or name == Path(__file__).name)


def sign(a, b):
    """Sign of sorting the concatenation of two disjoint increasing masks."""
    n = 0
    while a:
        low = a & -a
        n += (b & (low - 1)).bit_count()
        a -= low
    return (-1) ** n


class Form(dict):
    def __init__(self, data=0):
        if not isinstance(data, dict):
            data = {0: data}
        super().__init__((i, x) for i, x in data.items() if x)

    def __add__(self, other):
        out = self.copy()
        for i, x in Form(other).items():
            out[i] = out.get(i, 0) + x
        return Form(out)

    __radd__ = __add__

    def __neg__(self):
        return Form({i: -x for i, x in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        right = Form(other)
        for i, x in self.items():
            for j, y in right.items():
                if not i & j:
                    out[i | j] = out.get(i | j, 0) + sign(i, j) * x * y
        return Form(out)

    __rmul__ = __mul__

    def left(self, i):
        bit = 1 << i
        return Form({j ^ bit: sign(bit, j) * x for j, x in self.items() if bit & j})

    def exp(self):
        if 0 in self:
            raise ValueError("use only nilpotent exponents")
        val = term = Form(1)
        n = 0
        while term:
            n += 1
            term = Q(1, n) * (term * self)
            val += term
        return val


def gens(offset, length):
    return [Form({1 << i: 1}) for i in range(offset, offset + length)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def apply(mat, vec):
    return [dot(row, vec) for row in mat]


def plus(a, b, scale=1):
    return [x + scale * y for x, y in zip(a, b, strict=True)]


def tangent(fn):
    # Exact derivative at zero through degree four. In P at most two
    # sources occur. Each costs at most one K and one transported row.
    return (fn(-2) - 8 * fn(-1) + 8 * fn(1) - fn(2)) * Q(1, 12)


def check_algebra():
    x, y = gens(0, 2)
    check("order", not (x * y + y * x) and not (x * x) and x * y)
    check("left deletion", (x * y).left(0) == y and (x * y).left(1) == -x)
    lam = gens(0, 4)
    xi = gens(4, 2)
    eta = gens(6, 4)
    charge = [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]
    dk = [[0, -2, 1, 3], [2, 0, 4, -1], [-1, -4, 0, 2], [-3, 1, -2, 0]]
    rows = [[1, 2], [-1, 1], [3, 0], [1, -2]]
    drows = [[-2, 0], [1, -1], [2, 3], [0, 2]]
    b, vel = [1, 2, -3, 4], [3, -1, 2, 1]
    s = apply(rows, xi)
    vel0, vs = dot(vel, lam), dot(vel, s)
    # The first two eta slots model ordinary rows, the others an
    # untouched spectator. Keep all exterior coefficients simultaneously.
    def obs(u, h=0):
        return ((1 + h) * (1 + eta[0] * (u[0] + h * u[3]))
                * (1 + eta[1] * (u[1] - h * u[2]))
                * (1 + eta[2] * u[2]) * (1 + eta[3] * u[3]))

    def shift(u, sources, h=0):
        return plus(u, apply([plus(c, dc, h) for c, dc in zip(rows, drows)], sources), -1)

    def gluino(form):
        return dot(b, [form.left(i) for i in range(4)])

    witness = set()
    for rank in (0, 2, 4):
        k = [[int(rank >= 2) * 2 * x if i < 2 else int(rank == 4) * 3 * x
              for x in row] for i, row in enumerate(charge)]

        def S(u, mat=k):
            return dot(u, apply(mat, u)) * Q(1, 2)

        measure = S(lam).exp()

        def integrate(form):
            return Form({i >> 4: x for i, x in (measure * form).items() if i & 15 == 15})

        def logp(sources, h=0):
            mat = [plus(c, dc, h) for c, dc in zip(k, dk)]
            u = plus(lam, apply([plus(c, dc, h) for c, dc in zip(rows, drows)], sources))
            return S(u, mat) - S(lam, mat)

        # Build the corrected square independently using F^T xi = -C s,
        # D = -C K, C^{-1} = -C for this charge form.
        fxi = [-x for x in apply(charge, s)]

        def D(u):
            return [-x for x in apply(charge, apply(k, u))]

        linear = dot(fxi, D(lam))
        half = dot(fxi, D([-x for x in apply(charge, fxi)])) * Q(1, 2)
        check("joint square", (linear - half) == logp(xi))
        ps = logp(xi).exp()
        w = obs(shift(lam, xi))
        check("all ranks", bool(integrate(Form(1))) == (rank == 4))
        check("translation", integrate(ps * obs(lam)) == integrate(w) and integrate(w))
        xo = tangent(lambda h: obs(lam, h))
        txo = tangent(lambda h: obs(shift(lam, xi), h))
        check("velocity hit", integrate(ps * vel0 * xo) == integrate((vel0 - vs) * txo))
        check("ordinary shift", integrate(ps * gluino(obs(lam))) == integrate(gluino(w)))
        for mask in (1, 2, 3):
            t_src = [Form() if (mask >> i) & 1 else x for i, x in enumerate(xi)]
            r_src = plus(xi, t_src, -1)
            r, dr, dt = apply(rows, r_src), apply(drows, r_src), apply(drows, t_src)
            pt = logp(t_src).exp()
            invs, invt = (-logp(xi)).exp(), (-logp(t_src)).exp()
            check("finite inverse", ps * invs == pt * invt == Form(1))
            fq = gluino(ps) * invs - gluino(pt) * invt
            check("direct shift", integrate(fq * ps * obs(lam)) ==
                  integrate(dot(b, apply(k, r)) * w))
            raw = (tangent(lambda h: logp(xi, h).exp()) * invs
                   - tangent(lambda h: logp(t_src, h).exp()) * invt)
            lhs = integrate(vel0 * raw * ps * obs(lam))
            shared = dot(dt, apply(k, r))
            a = S(lam, dk) - S(plus(lam, r, -1), dk) + shared
            check("translated log", lhs == integrate(
                (vel0 - vs) * (a + dot(dr, apply(k, lam))) * w))
            dw = dot(dr, [w.left(i) for i in range(4)])
            derivative = dot(vel, dr)
            keep = integrate(-vel0 * dw)
            remove = integrate((vel0 - vs) * a * w - derivative * w + vs * dw)
            check("integrate by parts", lhs == keep + remove)
            for name, term in (("shared", (vel0 - vs) * shared * w),
                               ("derivative", derivative * w), ("chain sign", vs * dw),
                               ("velocity hit", vs * txo)):
                if integrate(term):
                    witness.add(name)
            if mask == 3:
                total = tangent(lambda h: obs(shift(lam, xi, h), h))
                check("marked chain", integrate(vel0 * txo) + keep == integrate(vel0 * total))
    for name in ("shared", "derivative", "chain sign", "velocity hit"):
        check("nonzero " + name, name in witness)


def check_field_order():
    # Pair deletion in field order, independent of the grouping formula.
    from functools import lru_cache

    def entry(left, right):
        if left >= 0 and right >= 0 or left < 0 and right < 0:
            return 0
        if left >= 0:
            return -entry(right, left)
        return -((-left + 1) ** right)

    @lru_cache(None)
    def pf(word):
        if not word:
            return 1
        return sum((-1) ** (j + 1) * entry(word[0], word[j])
                   * pf(word[1:j] + word[j + 1:]) for j in range(1, len(word)))

    for n in range(4):
        # Negative integers are equations. The active additional equation
        # is a new label. Nondegenerate minors make the signs visible.
        old = tuple(range(-n, n + 1))
        active = -n - 1
        for word in permutations(old):
            position = {x: i for i, x in enumerate(word)}
            total = 0
            for j in range(n + 1):
                passive = tuple(x for x in word if x != j)
                shift = (-1) ** position[j] * pf(passive)
                grouped = 0
                for ys in permutations(x for x in range(n + 1) if x != j):
                    pairs = tuple(zip(range(-n, 0), ys))
                    order = [position[j]] + [position[x] for pair in pairs for x in pair]
                    parity = (-1) ** sum(x > y for x, y in combinations(order, 2))
                    grouped += parity * prod(entry(*pair) for pair in pairs)
                check("passive pairing", grouped == shift and shift != 0)
                total += entry(active, j) * grouped
            check("active in front", total == pf((active,) + word) and total != 0)
            for i in range(len(word) + 1):
                placed = word[:i] + (active,) + word[i:]
                check("derivation sign", (-1) ** i * pf(placed) == total)
        pf.cache_clear()


def coefficients():
    # Deliberately distinguish q from one at a finite cutoff.
    for q, d, g, kap, c in product((Q(4, 5), Q(1), Q(17, 16)), (Q(2), Q(3, 4)),
                                   (Q(1, 10), Q(2, 31)), (Q(1, 9), Q(4, 29)),
                                   (Q(0), Q(1), Q(3, 2))):
        alpha = d * (g - 2 * c * kap / q)
        gauge = d * g - alpha
        gluino = -2 * d * kap * c
        check("mixed current", -q * gauge - gluino == 0)
        check("original", gauge + gluino == 2 * c * d * kap * (1 / q - 1))
        for i, j in product((0, 1), repeat=2):
            check("partial mark", -i * q * gauge - j * gluino == 2 * d * kap * c * (j - i))
        e = [(q - 1) * Q(i, 21) for i in range(1, 7)]
        change = Q(5, 17)
        for shift in (0, -q * change):
            check("six parts", -sum(e) * change - (change + shift) == -q * change - shift)


def moments():
    # u=2-2cos(q). Its jth constant Fourier coefficient is binom(2j,j).
    # Additional cos^2(q/2) is 1-u/4 on the two selected axes.
    def mean(monomial):
        def axis(i):
            n = monomial.count(i)
            return Q(comb(2*n, n)) - (Q(comb(2*n+2, n+1), 4) if i < 2 else 0)
        return prod(axis(i) for i in range(4))

    w = [(0,), (1,)]
    u = [(i,) for i in range(4)]
    p = list(combinations(range(4), 2))

    def weighted(*terms):
        return sum(mean(sum(t, ())) for t in product(w, *terms))

    check("mean W", weighted() == Q(1, 2))
    check("mean WP", weighted(p) == 9)
    check("zone bound", weighted(p) / (16 * 14 * 8) == Q(9, 1792))
    # sqrt(1+P/2) <= (17 + P/2)/8, the tangent at omega=4.
    den_g = Q(9, 8)*weighted() + weighted(p)/16 + weighted(u)/2
    den_gap = (weighted(p, u, p)/2 + Q(25, 16)*weighted(p, u, u)
               + weighted(p, u, u, p)/32)
    check("Cauchy", weighted()**2 / den_g == Q(2, 23)
          and weighted(p)**2 / den_gap == Q(288, 11215))

    # Independently propagate exponent histograms, with each axial
    # constant coefficient read from powers of 2-z-z^(-1).
    from functools import lru_cache

    def times(hist, factor):
        out = Counter()
        for powers, value in hist.items():
            for term in factor:
                old = list(powers)
                for i in term:
                    old[i] += 1
                out[tuple(old)] += value
        return out

    @lru_cache(None)
    def fourier(j):
        row = {0: 1}
        for _ in range(j):
            row = {i: 2 * row.get(i, 0) - row.get(i-1, 0) - row.get(i+1, 0)
                   for i in range(-j, j+1)}
        return row[0]

    @lru_cache(None)
    def raw(j, n):
        # mean of W P^j U^n
        hist = times({(0, 0, 0, 0): 1}, w)
        for factor in [p] * j + [u] * n:
            hist = times(hist, factor)
        def axis(r, i):
            return fourier(r) - (Q(fourier(r+1), 4) if i < 2 else 0)
        return sum(v * prod(axis(r, i) for i, r in enumerate(k)) for k, v in hist.items())

    for j, n, value in ((0, 0, Q(1, 2)), (0, 1, Q(7, 2)), (1, 0, 9),
                        (2, 1, Q(4913, 2)), (1, 2, 728), (2, 2, 25231)):
        check("independent moments", raw(j, n) == value == weighted(*([p]*j + [u]*n)))

    @lru_cache(None)
    def m(j, n, l):
        # t = 1-U/8
        return sum(comb(l, i) * Q(-1, 8)**i * raw(j, n+i) for i in range(l+1))

    def lower(trial, rhs, den):
        return (2 * sum(a * rhs(i) for i, a in enumerate(trial))
                - sum(a*b * den(i+j) for i, a in enumerate(trial)
                      for j, b in enumerate(trial)))

    g = lower((Q(7, 40), Q(1, 4)), lambda i: m(0, 0, i),
              lambda i: Q(2, 3)*m(0, 0, i) + m(1, 0, i)/12 + m(0, 1, i)/2)
    rho = Q(11, 4)
    gap = lower(tuple(Q(v, 10000) for v in (41, 126, 372, 729, 499)), lambda i: m(1, 0, i),
                lambda i: m(2, 1, i)/2 + ((rho+1)**2 * m(1, 2, i))/(4*rho)
                + m(2, 2, i)/(8*rho))
    check("published fractions", g == Q(15907, 153600)
          and gap == Q(1850788442656353, 36909875200000000))
    print("polynomial bounds for G and 2*kappa-G", g, gap)
    check("polynomial certificate", g > Q(1, 10) and gap > Q(1, 20))


if __name__ == "__main__":
    sources()
    check_algebra()
    check_field_order()
    coefficients()
    moments()
    print("checked", sum(COUNT.values()), "finite assertions")
    for label, count in sorted(COUNT.items()):
        print(f"  {label}: {count}")

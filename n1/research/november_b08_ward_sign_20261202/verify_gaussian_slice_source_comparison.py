#!/usr/bin/env python3
"""Exact complete Gaussian-slice source-comparison obstruction.

The finite auxiliary model is not the SU(2) Wilson measure. Every bosonic
state, canonical mode, source term and thermal orientation is retained.
"""

from fractions import Fraction as F
from pathlib import Path
import argparse
import hashlib
import json


CHECKS = 0
RADICAND = 35977


class Quadratic:
    """Exact a + b sqrt(35977), used only for the top spectral projector."""

    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def cast(x):
        return x if isinstance(x, Quadratic) else Quadratic(x)

    def __add__(self, other):
        other = self.cast(other)
        return Quadratic(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Quadratic(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-self.cast(other))

    def __rsub__(self, other):
        return self.cast(other) - self

    def __mul__(self, other):
        other = self.cast(other)
        return Quadratic(self.a * other.a + RADICAND * self.b * other.b,
                         self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __eq__(self, other):
        other = self.cast(other)
        return self.a == other.a and self.b == other.b

    def rational(self):
        if self.b:
            raise AssertionError("uncancelled irrational coefficient")
        return self.a


def zero(n):
    return [[F(0) for _ in range(n)] for _ in range(n)]


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(s, a):
    return [[s * x for x in row] for row in a]


def sub(a, b):
    return add(a, scale(-1, b))


def mul(a, b):
    n = len(a)
    out = zero(n)
    for i in range(n):
        for k in range(n):
            if a[i][k] == 0:
                continue
            for j in range(n):
                if b[k][j] != 0:
                    out[i][j] = out[i][j] + a[i][k] * b[k][j]
    return out


def transpose(a):
    return [list(row) for row in zip(*a)]


def trace(a):
    return sum((a[i][i] for i in range(len(a))), F(0))


def power(a, n):
    out = identity(len(a))
    while n:
        if n & 1:
            out = mul(out, a)
        a = mul(a, a)
        n //= 2
    return out


def thermal(left, right, rows):
    return sum((trace(mul(mul(mul(left, transpose(row)), right), row))
                for row in rows), F(0))


def lift(a, weights):
    out = zero(16)
    for g, weight in enumerate(weights):
        for i in range(8):
            for j in range(8):
                out[8 * g + i][8 * g + j] = weight * a[i][j]
    return out


def check(condition, label):
    global CHECKS
    if not condition:
        raise AssertionError(label)
    CHECKS += 1


def text_fraction(x):
    if isinstance(x, Quadratic):
        x = x.rational()
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def determinant2(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-cache", type=Path,
                        help="Optional directory holding the four exact pinned input basenames")
    args = parser.parse_args()
    i8, i16 = identity(8), identity(16)
    cs = []
    for i in range(3):
        c = zero(8)
        for mask in range(8):
            if mask & (1 << i):
                c[mask ^ (1 << i)][mask] = F(
                    (-1) ** ((mask & ((1 << i) - 1)).bit_count()))
        cs.append(c)
    for i in range(3):
        for j in range(3):
            check(add(mul(cs[i], cs[j]), mul(cs[j], cs[i])) == zero(8),
                  f"all annihilation CAR {i},{j}")
            check(add(mul(transpose(cs[i]), transpose(cs[j])),
                      mul(transpose(cs[j]), transpose(cs[i]))) == zero(8),
                  f"all creation CAR {i},{j}")
            check(add(mul(cs[i], transpose(cs[j])),
                      mul(transpose(cs[j]), cs[i])) == scale(F(i == j), i8),
                  f"all mixed CAR {i},{j}")

    pair = mul(cs[1], cs[2])
    jmark = add(scale(-1, mul(cs[0], pair)),
                mul(mul(cs[0], transpose(cs[1])), transpose(cs[2])))
    direct = zero(8)
    direct[0][7] = direct[6][1] = F(1)
    check(jmark == direct, "both complete cubic derivative transitions and signs")
    check(mul(pair, pair) == zero(8), "nilpotent pairing exponential is exact")
    check(trace(mul(transpose(jmark), jmark)) == 2, "full cubic mark rank")

    bs, hs, vs = [F(4), F(1, 4)], [F(1, 2), F(2)], [F(1, 64), F(1)]
    half = zero(16)
    for g, (b, h, v) in enumerate(zip(bs, hs, vs)):
        density = zero(8)
        frozen_inverse_half = zero(8)
        for mask in range(8):
            n = mask.bit_count()
            density[mask][mask] = b ** (3 - n)
            frozen_inverse_half[mask][mask] = h ** (3 - n)
            half[8 * g + mask][8 * g + mask] = F(2) ** (-n if g == 0 else n - 3)
            check(F(1, 64) <= density[mask][mask] <= 64,
                  f"complete strictly positive density {g},{mask}")
            check(half[8 * g + mask][8 * g + mask] ** 2 == v * density[mask][mask],
                  f"same-density transfer half {g},{mask}")
        for i, c in enumerate(cs):
            check(mul(mul(frozen_inverse_half, mul(c, density)), frozen_inverse_half)
                  == scale(h, c), f"exact normalized elementary source {g},{i}")
            check(mul(mul(frozen_inverse_half, mul(density, transpose(c))), frozen_inverse_half)
                  == scale(h, transpose(c)), f"exact reflected elementary source {g},{i}")
        derivative_density = scale(-1, add(mul(pair, density), mul(density, transpose(pair))))
        raw_mark = mul(cs[0], derivative_density)
        normalized_mark = mul(mul(frozen_inverse_half, raw_mark), frozen_inverse_half)
        check(normalized_mark == scale(h ** 3, jmark),
              f"full true pairing-density source derivative {g}")
        # Every coefficient of the complete quadratic-in-s density satisfies
        # this identity. Functional calculus then gives the constant
        # varying-half normalized elementary source h c_1 in the proof.
        quadratic_density = mul(mul(pair, density), transpose(pair))
        for coefficient in [density, derivative_density, quadratic_density]:
            check(mul(coefficient, cs[0]) == scale(b, mul(cs[0], coefficient)),
                  f"varying-half source must not replace raw derivative {g}")
        for s in [F(-1, 4), F(0), F(1, 4)]:
            e = sub(i8, scale(s, pair))
            check(mul(e, add(i8, scale(s, pair))) == i8,
                  f"no state removed by pairing congruence {g},{s}")
            gaussian = mul(mul(e, density), transpose(e))
            check(gaussian == add(add(density, scale(s, derivative_density)),
                                  scale(s ** 2, quadratic_density)),
                  f"complete Gaussian family polynomial {g},{s}")
        s = F(1, 4)
        plus = mul(mul(sub(i8, scale(s, pair)), density),
                   transpose(sub(i8, scale(s, pair))))
        minus = mul(mul(add(i8, scale(s, pair)), density),
                    transpose(add(i8, scale(s, pair))))
        check(scale(1 / (2 * s), mul(cs[0], sub(plus, minus))) == raw_mark,
              f"independent central-difference derivative {g}")

    kernel = zero(16)
    for g in range(2):
        for gp in range(2):
            for mask in range(8):
                kernel[8 * g + mask][8 * gp + mask] = F(3 if g == gp else 1, 4)
    transfer = mul(mul(half, kernel), half)
    check(determinant2([[F(3, 4), F(1, 4)], [F(1, 4), F(3, 4)]]) == F(1, 2),
          "strict scalar kernel determinant")
    check(F(3, 4) + F(1, 4) == 1 and F(3, 4) - F(1, 4) == F(1, 2),
          "both scalar kernel eigenvalues retained")
    blocks = []
    for n in range(4):
        block = [[F(3, 4) * F(4) ** (-n), F(1, 32)],
                 [F(1, 32), F(3, 4) * F(4) ** (n - 3)]]
        blocks.append(block)
        check(determinant2(block) == F(1, 128), f"positive complete occupation block {n}")
    for mask in range(8):
        n = mask.bit_count()
        for g in range(2):
            for gp in range(2):
                check(transfer[8 * g + mask][8 * gp + mask] == blocks[n][g][gp],
                      f"full sixteen-state construction {mask},{g},{gp}")
    parity = zero(16)
    for g in range(2):
        for mask in range(8):
            parity[8 * g + mask][8 * g + mask] = F((-1) ** mask.bit_count())
    check(mul(parity, transfer) == mul(transfer, parity), "parity-preserving full transfer")
    rows = [lift(c, hs) for c in cs] + [lift(transpose(c), hs) for c in cs]
    mark = lift(jmark, [h ** 3 for h in hs])
    marks = [mark, transpose(mark)]
    for row in rows + marks:
        check(add(mul(parity, row), mul(row, parity)) == zero(16), "complete odd source parity")

    check(trace(blocks[0]) == F(195, 256), "top-block trace")
    check(F(195) ** 2 - 4 * 512 == RADICAND, "top spectral discriminant")
    check(trace(blocks[1]) == F(15, 64), "excited block trace")
    check(F(60) ** 2 - 4 * 512 == 16 * 97, "excited spectral discriminant")
    for n in [1, 2]:
        difference = sub(scale(F(7, 32), identity(2)), blocks[n])
        check(difference[0][0] > 0 and difference[1][1] > 0
              and determinant2(difference) > 0, f"excited eigenvalue upper bound {n}")
    check(blocks[0][0][0] == F(3, 4), "top eigenvalue Rayleigh lower bound")
    check(blocks[0][1][1] == F(3, 256) < F(7, 32), "remaining top-block eigenvalue bound")
    check(F(7, 32) / F(3, 4) == F(7, 24), "complete normalized spectral ratio")

    p0 = [[Quadratic(F(1, 2), F(189, 2 * RADICAND)), Quadratic(0, F(8, RADICAND))],
          [Quadratic(0, F(8, RADICAND)), Quadratic(F(1, 2), F(-189, 2 * RADICAND))]]
    p = zero(16)
    for g in range(2):
        for gp in range(2):
            p[8 * g][8 * gp] = p0[g][gp]
            p[8 * g + 7][8 * gp + 7] = p0[1 - g][1 - gp]
    lam = Quadratic(F(195, 512), F(1, 512))
    check(mul(p, p) == p, "exact algebraic top projector")
    check(trace(p) == 2, "both top parity sectors retained")
    check(mul(transfer, p) == scale(lam, p), "same-transfer exact top eigenspace")
    q = sub(i16, p)
    for row in rows:
        check(mul(mul(p, row), p) == zero(16), "no omitted elementary top transition")
    coefficients = [thermal(p, p, rows), thermal(p, q, rows),
                    thermal(q, p, rows), thermal(q, q, rows)]
    check(coefficients == [F(0), F(51, 4), F(51, 4), F(153, 2)],
          "complete top/complement elementary coefficients")
    check(thermal(p, p, marks) == F(8450, RADICAND),
          "complete marked top coefficient including adjoint")
    check(thermal(i16, i16, rows) == 102, "all six full elementary Hilbert-Schmidt norms")
    check(F(8450, RADICAND) / 102 == F(4225, 1834827), "exact diverging-ratio prefactor")
    omitted_vacuum_transition = zero(8)
    omitted_vacuum_transition[6][1] = F(1)
    omitted = lift(omitted_vacuum_transition, [h ** 3 for h in hs])
    check(thermal(p, p, [omitted, transpose(omitted)]) == 0,
          "negative control: deleting one genuine density term changes the signal")

    examples = []
    hmatrix = [[hs[0], F(0)], [F(0), hs[1]]]
    dmatrix = [[hs[0] ** 3, F(0)], [F(0), hs[1] ** 3]]
    for n in [36, 39, 72]:
        t = n // 3
        left, right = power(transfer, n - t), power(transfer, t)
        elementary = thermal(left, right, rows)
        marked = thermal(left, right, marks)
        partition = trace(power(transfer, n))
        check(elementary > 0 and marked > 0 and partition > 0,
              f"strict full ordinary trace readings N={n}")
        check(partition == 2 * trace(power(blocks[0], n))
              + 6 * trace(power(blocks[1], n)), f"all-sixteen-state partition formula N={n}")
        block_elementary = F(0)
        for occupation, multiplicity in [(1, 3), (2, 6), (3, 3)]:
            block_elementary += multiplicity * (
                thermal(power(blocks[occupation], n - t),
                        power(blocks[occupation - 1], t), [hmatrix])
                + thermal(power(blocks[occupation - 1], n - t),
                          power(blocks[occupation], t), [hmatrix]))
        block_marked = F(0)
        for source, target in [(3, 0), (0, 3), (1, 2), (2, 1)]:
            block_marked += thermal(power(blocks[source], n - t),
                                    power(blocks[target], t), [dmatrix])
        check(elementary == block_elementary, f"independent occupation sum all elementary rows N={n}")
        check(marked == block_marked, f"independent occupation sum both cubic terms and adjoints N={n}")
        lower = F(4225, 1834827) * F(24, 7) ** t
        check(marked / elementary >= lower, f"strict positive same-transfer ratio bound N={n}")
        check((marked / partition) / (elementary / partition) == marked / elementary,
              f"identical complete ordinary partition cancellation N={n}")
        check(marked / partition <= 128, f"absolute two-orientation source bound survives N={n}")
        examples.append({"N": n, "t": t, "exact_lower_bound": text_fraction(lower)})

    root = Path(__file__).resolve().parent
    source_path = root / "gaussian_slice_source_comparison_sources.json"
    manifest = json.loads(source_path.read_text())
    checked_sources = 0
    if args.source_cache is not None:
        for source in manifest["sources"]:
            data = (args.source_cache / source["cache_file"]).read_bytes()
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            check(blob == source["git_blob"], "immutable source " + source["path"])
            checked_sources += 1
    artifacts = {}
    for name in ["gaussian_slice_source_comparison_obstruction.md", Path(__file__).name,
                 source_path.name]:
        artifacts[name] = hashlib.sha256((root / name).read_bytes()).hexdigest()
    print(json.dumps({
        "status": "pass", "checks": CHECKS,
        "arithmetic": "integers, fractions, exact quadratic-field projector; no floating-point assertions",
        "complete_bosonic_states": 2, "complete_canonical_modes": 3,
        "complete_transfer_states": 16, "elementary_rows_with_adjoints": 6,
        "density_derivative_terms": 2,
        "elementary_projector_coefficients": [text_fraction(x) for x in coefficients],
        "marked_top_coefficient": "8450/35977",
        "excited_spectral_ratio_upper": "7/24",
        "relative_ratio_lower": "4225/1834827 * (24/7)^(N/3)",
        "examples": examples,
        "source_cache_declared": args.source_cache is not None,
        "immutable_source_blobs_checked": checked_sources,
        "artifact_sha256": artifacts,
        "scope": "Complete auxiliary positive Gaussian-slice transfer counterexample to a generic relative-source lemma; not an SU(2) Wilson counterexample and no score claim.",
    }, indent=2))


if __name__ == "__main__":
    main()

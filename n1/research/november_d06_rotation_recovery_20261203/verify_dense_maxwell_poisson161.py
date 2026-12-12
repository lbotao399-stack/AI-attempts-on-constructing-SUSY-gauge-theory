"""Exact finite checks: original D06 mask orbit on a finite curl complex, not Wilson sampling."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, permutations, product
from pathlib import Path
import sys

PINS = {
    "literal_flat_maxwell160.md": "0826684d33eeaa6944e099370c4fe84be869b6dc",
    "mask_gap154.md": "199289fca28db4431575d9f1cfdf02c29449ab5c",
    "mask_gap_review154.md": "6f163c716e4761f1edce4de00e525286f8649507",
    "transported_heat_ward158.md": "3999db9b06897ba1766b2f9f4e16ce38a6bc39f0",
    "relative_dense_heat157.md": "c20b65dc98efb3ad37268d173e7770dd4aedcece",
    "dense_emission_gain160.md": "8af4d645b8319a5ab081bc6004d0513cfdaf20c1",
}


def verify_inputs(root):
    for name, pin in PINS.items():
        data = (root / name).read_bytes()
        assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == pin


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def mats():
    n = 2
    sites = list(product(range(n), repeat=4))
    edges = [(x, i) for x in sites for i in range(4)]
    edge_idx = {e: j for j, e in enumerate(edges)}
    faces = [(x, i, j) for x in sites for i, j in combinations(range(4), 2)]

    def sh(x, i):
        return tuple((v + (j == i)) % n for j, v in enumerate(x))

    cols = [[0] * len(faces) for _ in edges]
    for k, (x, i, j) in enumerate(faces):
        for e, sign in (((x, i), 1), ((sh(x, i), j), 1),
                        ((sh(x, j), i), -1), ((x, j), -1)):
            cols[edge_idx[e]][k] += sign

    def f4mul(a, b):
        v = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return v if v < 4 else v ^ 0b111

    def colour(x, i):
        t = 0
        for j in range(4):
            if x[j] & 1:
                t ^= j
        return t ^ f4mul(2 ^ (sum(x) % 2), i)

    original = [[(x, i) for x, i in edges if colour(x, i) == c] for c in range(4)]
    masks = Counter()
    for perm in permutations(range(4)):
        inversions = sum(perm[i] > perm[j] for i, j in combinations(range(4), 2))
        for signs in product((1, -1), repeat=4):
            if (sum(s < 0 for s in signs) + inversions) % 2:
                continue
            for t in sites:
                for mask in original:
                    result = []
                    for x, i in mask:
                        y = list(t)
                        for j in range(4):
                            y[perm[j]] += signs[j] * x[j]
                        if signs[i] < 0:
                            y[perm[i]] -= 1  # reversed edge is stored from its new tail
                        result.append(edge_idx[(tuple(q % n for q in y), perm[i])])
                    masks[tuple(sorted(result))] += 1
    return cols, masks



def axpy_tensor(out, c, d, w=1):
    for i, x in enumerate(c):
        if x:
            for j, y in enumerate(d):
                out[i * len(d) + j] += w * x * y


def check():
    cols, masks = mats()
    assert len(cols) == 64 and len(cols[0]) == 96
    total = masks.total()
    assert all(4*sum(w for mask, w in masks.items() if k in mask) == total
               for k in range(len(cols)))
    assert all(dot(c, c) == 6 for c in cols)
    assert all(dot(cols[i], cols[j]) == 0 for mask in masks for i, j in combinations(mask, 2))

    def apply_r6(mask, u):
        v = [0] * len(u)
        for e in mask:
            a = dot(cols[e], u)
            if a:
                for j, c in enumerate(cols[e]):
                    v[j] += a * c
        return v

    def apply_l(u):
        return apply_r6(range(len(cols)), u)

    a1_checks = 0
    for u in cols:
        pieces = [apply_r6(mask, u) for mask in masks]
        weighted = [sum(w*x for w, x in zip(masks.values(), xs, strict=True))
                    for xs in zip(*pieces, strict=True)]
        assert [4*x for x in weighted] == [total*y for y in apply_l(u)]
        assert all(apply_r6(mask, y) == [6*t for t in y]
                   for mask, y in zip(masks, pieces, strict=True))
        a1_checks += 1
    # Hence average R = L/24 on a spanning family of the actual exact curls.

    def scaled_bs_cs(c, d):
        # Commutator of D=L⊗I+I⊗L and sum_S (6R_S)⊗(6R_S).
        lc, ld = apply_l(c), apply_l(d)
        out = [0] * (len(c) * len(d))
        for mask, w in masks.items():
            rc, rd = apply_r6(mask, c), apply_r6(mask, d)
            axpy_tensor(out, apply_l(rc), rd, w)
            axpy_tensor(out, rc, apply_l(rd), w)
            axpy_tensor(out, apply_r6(mask, lc), rd, -w)
            axpy_tensor(out, rc, apply_r6(mask, ld), -w)
        return out

    # Genuine noncommutation on the exact-curl symmetric tensor space, not a toy matrix.
    counter = 0
    for c in cols[:12]:
        if any(scaled_bs_cs(c, c)):
            counter += 1
    assert counter > 0

    scalar_checks = 0
    for x, y in product((F(0), F(1)), repeat=2):
        assert 0 <= x*y <= (x+y)/2 <= 1-(1-x)*(1-y) <= x+y
        scalar_checks += 1
    for m, n in product(range(1, 33), repeat=2):
        x, y = F(m, 2), F(n, 2)
        assert 4*x*y <= (x+y)**2
        assert x*y <= 16*(x+y)
        scalar_checks += 1
    assert -2 + F(8, 5) + 2 * F(4, 3) == F(34, 15)
    assert -2 + F(8, 5) + 2 * F(41, 30) == F(7, 3)
    assert -2 + F(8, 5) + F(4, 3) == F(14, 15)
    # These exact checks do not certify operator estimates in the interacting theory.
    print(f"{len(masks)} distinct geometrical masks in the full proper orbit, "
          f"{a1_checks} exact curl spanning checks, "
          f"{counter} symmetric pair noncommutation witnesses, "
          f"{scalar_checks} rational inequalities")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: verify_dense_maxwell_poisson161.py <R160 scope>")
    verify_inputs(Path(sys.argv[1]))
    check()

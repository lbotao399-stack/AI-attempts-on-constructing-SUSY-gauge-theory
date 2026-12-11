#!/usr/bin/env python3
"""Exact finite evidence for the R154 mesh entropy bookkeeping.

The continuous spherical Poincare argument and Wilson signed tails are analytic
arguments in the source notes, not assertions tested by this program.
"""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from math import lcm
from pathlib import Path
import sys

PINS = {
    "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
    "collective134.md": "97ad7d945335f44be0571344c4142ff9559f9e96",
    "source_gradient_star_fisher.md": "98b5ef7e340a7f5c198826b85fdb7cfef160d4d8",
    "center_quotient_covariant_transport.md": "cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9",
    "patch_mesh153.md": "45f31d74ee7f00ca84511ad493a2156c4ccb9a44",
}
for file, sha in PINS.items():
    data = (Path(sys.argv[1]) / file).read_bytes()
    assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == sha, file


def add_logs(out, coeff, x):
    """Symbolic coefficient of each prime log; all comparisons exact."""
    for z, sign in ((x.numerator, 1), (x.denominator, -1)):
        d = 2
        while d * d <= z:
            while z % d == 0:
                out[d] += sign * coeff
                z //= d
            d += 1
        if z > 1:
            out[z] += sign * coeff


def kl(p, q, w=Q(1), out=None):
    out = defaultdict(Q) if out is None else out
    for a, b in zip(p, q, strict=True):
        add_logs(out, w * a, a / b)
    return out


def pos_log(out):
    d = lcm(*(x.denominator for x in out.values()))
    pos, neg = 1, 1
    for p, k in out.items():
        integer = int(k * d)
        if integer >= 0:
            pos *= p**integer
        else:
            neg *= p**(-integer)
    return pos >= neg


chain = mixture = tc = 0
for p0, p1, p2, p3 in product(range(1, 5), repeat=4):
    total = p0 + p1 + p2 + p3
    joint = [Q(k, total) for k in (p0, p1, p2, p3)]
    px = [joint[0] + joint[1], joint[2] + joint[3]]
    py = [joint[0] + joint[2], joint[1] + joint[3]]
    pyx = [[joint[2 * i + j] / px[i] for j in range(2)] for i in range(2)]
    # Exact product KL chain and decomposition into actual total correlation.
    qx, qy = (Q(2, 3), Q(1, 3)), (Q(1, 4), Q(3, 4))
    total_kl = kl(joint, [x * y for x, y in product(qx, qy)])
    chain_diff = kl(px, qx, Q(-1), defaultdict(Q, total_kl))
    for pi, row in zip(px, pyx, strict=True):
        kl(row, qy, -pi, chain_diff)
    assert all(k == 0 for k in chain_diff.values())
    chain += 1
    tc_diff = kl(joint, [x * y for x, y in product(px, py)], Q(-1),
                 defaultdict(Q, total_kl))
    kl(px, qx, Q(-1), tc_diff)
    kl(py, qy, Q(-1), tc_diff)
    assert all(k == 0 for k in tc_diff.values())
    tc += 1
    # Convexity for the exact conditionals, not independence.
    mix_diff = kl(py, qy, Q(-1))
    for pi, row in zip(px, pyx, strict=True):
        kl(row, qy, pi, mix_diff)
    assert pos_log(mix_diff)
    mixture += 1

# Exact pair mask geometry even on periodic lattices. Store only direction 0
# at even transverse-coordinate parity. Each plaquette has at most one.
plaquettes = 0
for n in (2, 4, 6):
    for x in product(range(n), repeat=4):
        for i in range(4):
            for j in range(i + 1, 4):
                xi = tuple((t + (k == i)) % n for k, t in enumerate(x))
                xj = tuple((t + (k == j)) % n for k, t in enumerate(x))
                edges = ((x, i), (xi, j), (xj, i), (x, j))
                assert sum(d == 0 and sum(z[1:]) % 2 == 0
                           for z, d in edges) <= 1
                plaquettes += 1
    assert sum(sum(x[1:]) % 2 == 0 for x in product(range(n), repeat=4)) == n**4 // 2

assert Q(1) + Q(1, 16) == Q(17, 16)
assert Q(3) + Q(17, 16) == Q(65, 16)
assert Q(15, 16) * (6 - Q(3, 8)) == Q(675, 128)
assert 4 * Q(675, 128) - 4 == Q(547, 32)
assert Q(547, 32) > 7
print(f"{len(PINS)} source pins; {chain} KL chains; {tc} total correlations; "
      f"{mixture} exact mixtures; {plaquettes} periodic plaquettes; "
      "rate and rare-price rational checks passed")

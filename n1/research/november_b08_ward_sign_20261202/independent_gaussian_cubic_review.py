#!/usr/bin/env python3
"""Independent 16-state reconstruction of the full density/CAR obstruction.

The example is not the Wilson gauge theory.  It tests the proposed
implication from positive Gaussian density, positive K, full Fock space,
and complete one-field rows to a propagated cubic/linear comparison.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp


def main() -> None:
    assertions = 0

    def check_equal(actual, expected):
        nonlocal assertions
        if isinstance(actual, sp.MatrixBase):
            assert (actual - expected).applyfunc(sp.simplify) == sp.zeros(*actual.shape)
        else:
            assert sp.simplify(actual - expected) == 0
        assertions += 1

    eye8 = sp.eye(8)
    c = []
    for mode in range(3):
        mat = sp.zeros(8)
        for occupied in range(8):
            if (occupied >> mode) & 1:
                lowered = occupied ^ (1 << mode)
                mat[lowered, occupied] = (-1) ** ((occupied & ((1 << mode) - 1)).bit_count())
        c.append(mat)
    for i in range(3):
        for j in range(3):
            check_equal(c[i] * c[j] + c[j] * c[i], sp.zeros(8))
            check_equal(c[i] * c[j].T + c[j].T * c[i], eye8 if i == j else sp.zeros(8))
    number = sum((a.T * a for a in c), sp.zeros(8))
    check_equal(number, sp.diag(*[i.bit_count() for i in range(8)]))

    pair = c[1] * c[2]
    J = -c[0] * pair - c[0] * pair.T
    explicit_J = sp.zeros(8)
    explicit_J[0, 7] = 1
    explicit_J[6, 1] = 1
    check_equal(J, explicit_J)
    s = sp.Symbol("s", real=True)
    densities = []
    multipliers = []
    for b, v, h in [
        (sp.Integer(4), sp.Rational(1, 64), sp.Rational(1, 2)),
        (sp.Rational(1, 4), sp.Integer(1), sp.Integer(2)),
    ]:
        density = sp.diag(*[b ** (3 - i.bit_count()) for i in range(8)])
        inverse_half = sp.diag(*[b ** sp.Rational(i.bit_count() - 3, 2) for i in range(8)])
        moved = (eye8 - s * pair) * density * (eye8 - s * pair.T)
        # Both pairing factors are exact exponentials since pair**2=0.
        check_equal(pair * pair, sp.zeros(8))
        check_equal(pair.T * pair.T, sp.zeros(8))
        check_equal(moved.subs(s, 0), density)
        check_equal(inverse_half * (c[0] * moved).diff(s).subs(s, 0) * inverse_half, h ** 3 * J)
        for a in c:
            check_equal(inverse_half * a * density * inverse_half, h * a)
            check_equal(inverse_half * density * a.T * inverse_half, h * a.T)
        densities.append(density)
        multipliers.append(sp.diag(*[sp.sqrt(v * density[i, i]) for i in range(8)]))

    K = sp.Matrix([[sp.Rational(3, 4), sp.Rational(1, 4)],
                   [sp.Rational(1, 4), sp.Rational(3, 4)]])
    check_equal(K.det(), sp.Rational(1, 2))
    check_equal(K * sp.ones(2, 1), sp.ones(2, 1))
    M = sp.diag(*multipliers)
    T = M * sp.kronecker_product(K, eye8) * M
    for occupied in range(8):
        n = occupied.bit_count()
        block = T.extract([occupied, 8 + occupied], [occupied, 8 + occupied])
        check_equal(block, sp.Matrix([
            [sp.Rational(3, 4) * 4 ** (-sp.Integer(n)), sp.Rational(1, 32)],
            [sp.Rational(1, 32), sp.Rational(3, 4) * 4 ** (sp.Integer(n) - 3)]
        ]))
    parity = sp.diag(*[(-1) ** i.bit_count() for _ in range(2) for i in range(8)])
    check_equal(T * parity - parity * T, sp.zeros(16))

    discriminant = sp.sqrt(35977)
    top = (195 + discriminant) / 512
    low = (195 - discriminant) / 512
    one_high = (15 + sp.sqrt(97)) / 128
    one_low = (15 - sp.sqrt(97)) / 128
    check_equal(top + low, sp.Rational(195, 256))
    check_equal(top * low, sp.Rational(1, 128))
    # Exact rational comparisons, with both sides positive before squaring.
    assert 35977 > 189 ** 2  # top > 3/4
    assertions += 1
    assert 35977 < 195 ** 2  # low > 0
    assertions += 1
    assert 35977 > 83 ** 2   # low < 7/32
    assertions += 1
    assert 97 < 13 ** 2      # one_high < 7/32
    assertions += 1
    assert 97 < 15 ** 2      # one_low > 0
    assertions += 1
    for n, occupied in [(0, 0), (1, 1), (2, 3), (3, 7)]:
        block = T.extract([occupied, 8 + occupied], [occupied, 8 + occupied])
        roots = [top, low] if n in (0, 3) else [one_high, one_low]
        for root in roots:
            check_equal((block - root * sp.eye(2)).det(), 0)

    projection = sp.zeros(16)
    for occupied in (0, 7):
        indices = [occupied, 8 + occupied]
        block = T.extract(indices, indices)
        projector = (block - low * sp.eye(2)) / (top - low)
        for i in range(2):
            for j in range(2):
                projection[indices[i], indices[j]] = projector[i, j]
    check_equal(projection * projection, projection)
    check_equal(projection.T, projection)
    check_equal(sp.trace(projection), 2)
    check_equal(T * projection, top * projection)

    H = sp.diag(sp.Rational(1, 2), 2)
    linear = [sp.kronecker_product(H, a) for a in c]
    linear += [a.T for a in linear]
    for a in linear:
        check_equal(projection * a * projection, sp.zeros(16))
    check_equal(sum(sp.trace(a.T * a) for a in linear), 102)
    complement = sp.eye(16) - projection
    for left, right, expected in [
        (projection, projection, 0),
        (complement, projection, sp.Rational(51, 4)),
        (projection, complement, sp.Rational(51, 4)),
        (complement, complement, sp.Rational(153, 2)),
    ]:
        check_equal(sum(sp.trace((left * a * right).T * (left * a * right))
                        for a in linear), expected)
    check_equal(sum((a.T * a for a in linear), sp.zeros(16)),
                sp.kronecker_product(3 * H ** 2, eye8))
    check_equal(J.T * J * J.T * J, J.T * J)
    block0 = T.extract([0, 8], [0, 8])
    block1 = T.extract([1, 9], [1, 9])
    check_equal(sp.trace(T ** 3), 2 * sp.trace(block0 ** 3) + 6 * sp.trace(block1 ** 3))

    R = sp.kronecker_product(H ** 3, J)
    top_square = sum(sp.trace((projection * a * projection).T * (projection * a * projection))
                     for a in (R, R.T))
    check_equal(top_square, sp.Rational(8450, 35977))
    check_equal(sp.Rational(8450, 35977) / 102, sp.Rational(4225, 1834827))
    check_equal(sp.Rational(7, 32) / sp.Rational(3, 4), sp.Rational(7, 24))

    here = Path(__file__).resolve().parent
    result = {
        "status": "PASS",
        "reviewer": "OpenAI ChatGPT, GPT-6 Astra Pro, /root/negative_bridge",
        "fock_states": 8,
        "boson_states": 2,
        "full_dimension": 16,
        "exact_assertions": assertions,
        "original_Wilson_transfer": False,
        "score_claim": False,
        "linear_Hilbert_Schmidt_square_sum": 102,
        "top_cubic_square_sum": "8450/35977",
        "relative_lower_bound": "(4225/1834827)*(24/7)^(N/3)",
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()


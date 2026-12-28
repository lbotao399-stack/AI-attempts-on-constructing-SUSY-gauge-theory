#!/usr/bin/env python3
"""Exact auxiliary checks for the P01 positive block certificate.

Standard-library Fraction only. No physical Wilson transfer, source integral,
or uniform interacting comparison is evaluated. Both thermal trace families,
four outputs, two complete common-momentum blocks and zero-gap weights remain.
"""
from fractions import Fraction as F
from pathlib import Path
import json


def mat(rows):
    return tuple(tuple(F(x) for x in row) for row in rows)


def ident(n=4):
    return mat([[int(i == j) for j in range(n)] for i in range(n)])


def zero(n=4):
    return mat([[0] * n for _ in range(n)])


def add(a, b):
    return tuple(tuple(x + y for x, y in zip(ar, br))
                 for ar, br in zip(a, b))


def sub(a, b):
    return add(a, scale(b, -1))


def scale(a, s):
    return tuple(tuple(F(s) * x for x in row) for row in a)


def transpose(a):
    return tuple(zip(*a))


def mul(a, b):
    bt = transpose(b)
    return tuple(tuple(sum(x * y for x, y in zip(ar, bc))
                       for bc in bt) for ar in a)


def diag(d):
    return mat([[d[i] if i == j else 0 for j in range(len(d))]
                for i in range(len(d))])


def comm(a, b):
    return sub(mul(a, b), mul(b, a))


def sandwich(a, x, b):
    return mul(mul(a, x), b)


def column_add(a, b):
    return tuple(add(x, y) for x, y in zip(a, b))


def column_sub(a, b):
    return tuple(sub(x, y) for x, y in zip(a, b))


def odd(u):
    u = mat(u)
    return mat([[0, 0, u[0][0], u[0][1]],
                [0, 0, u[1][0], u[1][1]],
                [u[0][0], u[1][0], 0, 0],
                [u[0][1], u[1][1], 0, 0]])


def qinner(cs, ds, eigblocks, t):
    n = 3 * t
    z = sum(r ** n for eig in eigblocks for r in eig)
    total = F(0)
    for cblock, dblock, eig in zip(cs, ds, eigblocks):
        for k in range(t):
            for p, q in ((2*t-3-k, t-3+k),
                         (2*t-4-k, t-2+k)):
                for c, d in zip(cblock, dblock):
                    total += sum(c[i][j] * d[i][j] *
                                 eig[i]**p * eig[j]**q
                                 for i in range(4) for j in range(4))
    return total / (4 * n**3 * z)


def hinter(ms, ns, eigblocks, t, band=False, zero_gap=False):
    n = 3 * t
    z = sum(r ** n for eig in eigblocks for r in eig)
    total = F(0)
    for mblock, nblock, eig in zip(ms, ns, eigblocks):
        for m, nn in zip(mblock, nblock):
            for i, r in enumerate(eig):
                for j, s in enumerate(eig):
                    if band and r == s:
                        continue
                    if zero_gap and r != s:
                        continue
                    w = (r**(t-2)*s**(2*t-2) +
                         r**(2*t-2)*s**(t-2)) / 2
                    total += w * m[i][j] * nn[i][j]
    return total / (n**3 * z)


def commcols(ms, eigblocks):
    return tuple(tuple(comm(diag(eig), m) for m in block)
                 for block, eig in zip(ms, eigblocks))


def extract_band(ms, eigblocks):
    # Every nonzero gap is log 2. The fixed band is [log 2, 2 log 2].
    # Its flattening multiplier sqrt(d_t(log 2)/d_t(u)) equals one
    # on that positive gap, and zero at the retained zero-gap atoms.
    return tuple(tuple(mat([[m[i][j] if eig[i] != eig[j] else 0
                             for j in range(4)] for i in range(4)])
                       for m in block)
                 for block, eig in zip(ms, eigblocks))


def block2(a, b, c, d):
    return tuple(tuple(ar) + tuple(br) for ar, br in zip(a, b)) + \
        tuple(tuple(cr) + tuple(dr) for cr, dr in zip(c, d))


def qpair_identity(ms, eigblocks, t):
    cs = commcols(ms, eigblocks)
    dlow = F(3, 4) * F(2**t - 1, 2**t + 1)
    qi = qinner(cs, cs, eigblocks, t)
    hi = hinter(ms, ms, eigblocks, t, band=True)
    assert qi == dlow * hi
    hzero = hinter(ms, ms, eigblocks, t, zero_gap=True)
    hfull = hinter(ms, ms, eigblocks, t)
    assert hzero > 0 and hi > 0 and hfull == hi + hzero
    return qi, hi, hzero, hfull, dlow


def run():
    i4 = ident()
    parity = diag((1, 1, -1, -1))
    s = mat([[0, 0, 1, 0], [0, 0, 0, 1],
             [1, 0, 0, 0], [0, 1, 0, 0]])
    v = mat([[0, 1, 0, 0], [1, 0, 0, 0],
             [0, 0, 0, 1], [0, 0, 1, 0]])
    raw = (odd([[1, 2], [3, 4]]), odd([[2, -1], [1, 3]]),
           odd([[1, 4], [-2, 2]]), odd([[-1, 3], [2, 1]]))
    eigblocks = (tuple(map(F, (1, F(1, 2), 1, F(1, 2)))),
                 tuple(map(F, (F(3, 4), F(3, 8), F(3, 4), F(3, 8)))))
    for a in raw:
        assert transpose(a) == a
        assert add(mul(parity, a), mul(a, parity)) == zero()
    assert mul(s, s) == i4 and transpose(s) == s
    marks = tuple(tuple(sandwich(diag(eig), a, diag(eig)) for a in raw)
                  for eig in eigblocks)
    magnetic = tuple(tuple(scale(add(m, sandwich(s, m, s)), F(1, 4))
                           for m in block) for block in marks)
    bandmarks = extract_band(marks, eigblocks)
    currents = commcols(marks, eigblocks)
    jcurrents = commcols(bandmarks, eigblocks)
    bcurrents = commcols(magnetic, eigblocks)
    for block, jblock, bblock, eig in zip(currents, jcurrents, bcurrents,
                                        eigblocks):
        assert comm(diag(eig), s) == zero()
        assert block == jblock
        assert bblock == tuple(scale(add(c, sandwich(s, c, s)), F(1, 4))
                               for c in jblock)

    out = {"kind": "auxiliary_exact_operator_algebra",
           "physical_wilson_integral_evaluated": False,
           "physical_comparison_proved": False,
           "source_outputs": 4, "complete_momentum_blocks": 2,
           "fixed_band": "[log(2), 2 log(2)]", "periods": []}
    for t in (12, 13):
        g, hi, hz, c2, k0 = qpair_identity(marks, eigblocks, t)
        b = qinner(bcurrents, bcurrents, eigblocks, t)
        cb = qinner(currents, bcurrents, eigblocks, t)
        electric = tuple(column_sub(cblock, bblock)
                         for cblock, bblock in zip(currents, bcurrents))
        a = qinner(electric, electric, eigblocks, t)
        cross = qinner(electric, bcurrents, eigblocks, t)
        assert g == a + 2*cross + b
        assert a + cross == g - cb
        assert b / g == F(9, 64)
        assert (a + cross) / g == F(23, 32)
        assert b <= g / 4
        assert a + cross >= g / 2
        mu = hi / c2
        assert F(0) < mu < F(1)
        assert k0 * mu == g / c2

        # The full block inequality has a displayed exact positive factor.
        for eig in eigblocks:
            for j in range(t):
                for p, q in ((2*t-3-j, t-3+j),
                             (2*t-4-j, t-2+j)):
                    lp = diag(tuple(r**p for r in eig))
                    rq = diag(tuple(r**q for r in eig))
                    v1, v2 = scale(i4, F(1, 2)), scale(s, F(1, 2))
                    gram = block2(sandwich(transpose(v1), lp, v1),
                                  sandwich(transpose(v1), lp, v2),
                                  sandwich(transpose(v2), lp, v1),
                                  sandwich(transpose(v2), lp, v2))
                    defect = sub(scale(block2(lp, zero(), zero(), lp),
                                       F(1, 2)), gram)
                    factor = scale(block2(lp, scale(mul(lp, s), -1),
                                          scale(mul(s, lp), -1),
                                          sandwich(s, lp, s)), F(1, 4))
                    assert defect == factor
                    # Factor is (1/4) [I;-S] lp [I,-S], hence PSD
                    # for positive diagonal lp; no numeric eigenvalue test.
                    right = add(sandwich(v1, rq, transpose(v1)),
                                sandwich(v2, rq, transpose(v2)))
                    assert right == scale(rq, F(1, 2))

        # Negative control: omitted cross blocks falsely claim coefficient1/2.
        false_kappa2 = F(1, 2)
        identity_map = tuple(tuple(add(scale(c, F(1, 2)),
                                       scale(c, F(1, 2))) for c in block)
                             for block in currents)
        norm_identity = qinner(identity_map, identity_map, eigblocks, t)
        assert norm_identity == g > false_kappa2 * g

        # Exact source-level product rule, including both external legs.
        swapped_marks = tuple(tuple(sandwich(v, m, v) for m in block)
                              for block in marks)
        lhs = commcols(swapped_marks, eigblocks)
        main = tuple(tuple(sandwich(v, c, v) for c in block)
                     for block in currents)
        left = tuple(tuple(sandwich(comm(diag(eig), v), m, v)
                           for m in block)
                     for block, eig in zip(marks, eigblocks))
        right = tuple(tuple(sandwich(v, m, comm(diag(eig), v))
                            for m in block)
                      for block, eig in zip(marks, eigblocks))
        summed = tuple(column_add(column_add(a0, el), er)
                       for a0, el, er in zip(main, left, right))
        assert lhs == summed
        assert lhs != tuple(column_add(a0, el) for a0, el in zip(main, left))
        assert lhs != tuple(column_add(a0, er) for a0, er in zip(main, right))
        ll = qinner(left, left, eigblocks, t)
        rr = qinner(right, right, eigblocks, t)
        lr = qinner(left, right, eigblocks, t)
        residual = tuple(column_add(el, er) for el, er in zip(left, right))
        ee = qinner(residual, residual, eigblocks, t)
        assert ll > 0 and rr > 0 and lr != 0
        assert ee == ll + rr + 2 * lr
        assert ee != ll + rr

        # A second, positive mixed pairing makes dropping the cross term
        # falsely underestimate the residual: 4 G is replaced by 2 G.
        positive_raw = tuple(scale(odd([[0, 1], [1, 0]]), a)
                             for a in (1, 2, 3, 4))
        positive_marks = tuple(tuple(sandwich(diag(eig), m, diag(eig))
                                     for m in positive_raw)
                               for eig in eigblocks)
        positive_c = commcols(positive_marks, eigblocks)
        positive_g = qinner(positive_c, positive_c, eigblocks, t)
        positive_left = tuple(tuple(sandwich(comm(diag(eig), v), m, v)
                                    for m in block)
                              for block, eig in zip(positive_marks, eigblocks))
        positive_right = tuple(tuple(sandwich(v, m, comm(diag(eig), v))
                                     for m in block)
                               for block, eig in zip(positive_marks, eigblocks))
        assert positive_left == positive_c == positive_right
        positive_lr = qinner(positive_left, positive_right, eigblocks, t)
        positive_sum = tuple(column_add(el, er)
                             for el, er in zip(positive_left, positive_right))
        positive_ee = qinner(positive_sum, positive_sum, eigblocks, t)
        assert positive_lr == positive_g > 0
        assert positive_ee == 4*positive_g > 2*positive_g

        out["periods"].append({
            "N": 3*t, "t": t, "all_two_arc_powers_checked": 2*t,
            "mu": str(mu), "zero_gap_fraction": str(hz/c2),
            "band_weight_identity": "Q(J,J)=d_t(log2) H_I=G",
            "B_over_G": str(b/g), "R_over_G": str((a+cross)/g),
            "certified_kappa": "1/2", "eta": "0",
            "positive_block_factorization": True,
            "cross_block_omission_negative_control": {
                "actual_ratio": "1", "false_upper": "1/2",
                "correct_alpha": "2"},
            "external_leg_residual": {
                "left_over_G": str(ll/g), "right_over_G": str(rr/g),
                "mixed_over_G": str(lr/g),
                "combined_over_G": str(ee/g),
                "dropping_either_leg_fails": True},
            "positive_residual_cross_negative_control": {
                "left_over_G": "1", "right_over_G": "1",
                "mixed_over_G": "1", "actual_combined_over_G": "4",
                "false_cross_dropped_value_over_G": "2"}})
    out["groups_passed"] = [
        "complete_two_arc_flattened_band_with_zero_gap_atoms",
        "positive_block_certificate_with_full_cross_products",
        "negative_control_omitted_block_cross_products",
        "exact_two_external_legs_and_residual_cross_norm"]
    return out


if __name__ == "__main__":
    result = run()
    print(json.dumps(result, indent=2, sort_keys=True))

"""Exact scalar-probe determinants at noncommuting and saturated configurations."""

import sympy as s


def quaternion(z, w=0):
    z, w = s.sympify(z), s.sympify(w)
    return s.Matrix([[z, w], [-s.conjugate(w), s.conjugate(z)]])


def check(base, rows, wilson):
    rank = base.rows
    strength = s.Rational(3, 2)
    previous = base
    nonzero = saturated = 0
    for row in rows:
        shift = strength * row.H * row
        updated = previous + (s.I * shift if wilson else shift)
        old_det, new_det = map(s.factor, (previous.det(), updated.det()))
        if not new_det:
            assert old_det == 0
            previous = updated
            continue
        compressed = (row * updated.inv() * row.H).applyfunc(s.cancel)
        scalar = compressed[0, 0]
        assert compressed == scalar * s.eye(2)
        if wilson:
            ratio = 1 - s.I * strength * scalar
            assert s.Abs(1 - 2 * s.I * strength * scalar) <= 1
        else:
            ratio = 1 - strength * scalar
            assert 0 <= ratio <= 1
        assert s.simplify(old_det - new_det * ratio**2) == 0
        saturated += int(old_det == 0)
        nonzero += 1
        previous = updated
    assert rank == previous.rows
    return nonzero, saturated


if __name__ == "__main__":
    zero, eye = s.zeros(2), s.eye(2)
    q = quaternion(2 + s.I, 1 - s.I)
    chirality = s.diag(1, 1, -1, -1)
    rows = [eye.row_join(zero), zero.row_join(eye),
            quaternion(1, s.I).row_join(zero), zero.row_join(quaternion(s.I, 2))]
    total = [0, 0]
    for off in (q, zero):
        native = zero.row_join(off).col_join((-off.H).row_join(zero))
        tests = ((native, False), (chirality * native, True),
                 (chirality * native + s.diag(2, 2, -3, -3), True))
        for base, wilson in tests:
            count, saturated = check(base, rows, wilson)
            total[0] += count
            total[1] += saturated
    assert total[1] >= 2
    print("exact two-row ratios; including first saturation", total)

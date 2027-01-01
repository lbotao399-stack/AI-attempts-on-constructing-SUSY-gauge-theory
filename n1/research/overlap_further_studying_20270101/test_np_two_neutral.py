"""Exterior signs and exact quotient transport for two-neutral-pairs.md."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_np_signed_gram import inv, times, lin, norm2


def wedge(out, coeff, *letters):
    if len(letters) != len(set(letters)):
        return
    sign = (-1)**sum(a > b for i, a in enumerate(letters) for b in letters[i+1:])
    out[tuple(sorted(letters))] += sign*coeff


def colors():
    first, second, contracted = Counter(), Counter(), Counter()
    for a, b, i, j in product(range(3), range(3), range(2), range(2)):
        # p indices 0..5, m indices 6..11
        p, q = 2*a+i, 2*b+1-i
        u, v = 6+2*a+j, 6+2*b+1-j
        eps = (-1)**(i+j)
        wedge(first, eps, p, 2*a+1-i, 6+2*b+j, v)
        wedge(second, eps, p, u, q, v)
        wedge(contracted, -eps, p, q, u, v)
    assert contracted == second
    rows = [[Q(col[k]) for k in ((0, 1, 8, 9), (0, 3, 6, 9))]
            for col in (first, second)]
    assert rows == [[4, 0], [0, -2]]
    for key in first.keys() | second.keys():
        assert sum(1 if i < 6 else -1 for i in key) == 0
    return rows


def transport(probes, m):
    moving = [[Q(2), Q(1)], [Q(-3), Q(4)]]
    fixed = [[Q(1), Q(-2)], [Q(3), Q(2)]]
    physical = lin((m**-6, fixed))
    controls = times(times(probes, moving), physical)
    raw = times(times([[Q(3), Q(-7)]], moving), physical)
    row = times(raw, inv(controls))
    assert row == [[Q(3, 4), Q(7, 2)]]
    state = [[Q(1, 2)], [Q(8, 9)]]
    err = lin((m**-8, [[Q(1)], [Q(-3)]]))
    signal = lin((1, times(controls, state)), (1, err))
    fit = times(inv(controls), signal)
    assert norm2(lin((1, fit), (-1, state))) <= m**-4
    assert norm2(lin((1, times(row, signal)), (-1, times(raw, state)))) <= 100*m**-16


if __name__ == "__main__":
    p = colors()
    for m in (2, 5, 10, 100, 10000):
        transport(p, Q(m))
    print("Two neutral pairs: 36 tensor terms, exterior signs and five calibration scales passed")

"""Exact mass flip, marked Pfaffian, relative contraction and dilation checks."""

from itertools import combinations

import sympy as sp

from check_sparse_wilson_majorana_endpoint import bordered, pfaffian, source_blade


def plane_subsets():
    for size in range(5):
        yield from combinations(range(4), size)


def check_operators():
    # A nonnormal charge-compatible stencil and a decoupled last charge pair.
    pair = sp.Matrix([[0, 1], [-1, 0]])
    charge = sp.diag(pair, pair, pair, pair)
    gamma = sp.diag(1, 1, 1, 1, -1, -1, -1, -1)
    identity = sp.eye(8)
    dirac = 4 * identity
    dirac[:2, 2:4] = dirac[2:4, :2] = sp.eye(2)
    mixed = sp.diag(1, -1)
    dirac[:2, 4:6] = mixed
    dirac[4:6, :2] = -mixed
    wilson = (dirac + dirac.H) / 2
    assert dirac.H == gamma * dirac * gamma
    assert charge * dirac == -(charge * dirac).T
    assert dirac.H * dirac != dirac * dirac.H
    assert (8 * wilson - dirac.H * dirac).is_positive_semidefinite

    rows = sp.Matrix([[1, 0, sp.I, 0, 0, 0, 1, 0],
                      [0, 1, 0, 1, 0, -sp.I, 0, 1],
                      [0, 0, 1, 0, 1, 0, 0, 0],
                      [0, 0, 0, 1, 0, 1, 0, 0]])
    singular_mark = False
    reversed_mark = False
    for b in (sp.Rational(1, 2), sp.Integer(4)):
        donor = dirac + b * identity
        reference = pfaffian(charge * donor)
        inverse = (charge * donor).inv()
        relative = (dirac - b * identity) * donor.inv()
        deficit = identity - relative.H * relative
        assert (deficit - 4 * b * wilson / (8 + b)**2).is_positive_semidefinite
        for subset in plane_subsets():
            slots = [i for plane in subset for i in (2 * plane, 2 * plane + 1)]
            embed = identity.extract(range(8), slots)
            local = -2 * b * embed.T * charge * embed
            local_inverse = local.inv() if slots else sp.zeros(0)
            target = charge * donor + embed * local * embed.T
            vacuum = pfaffian(target)
            compressed = relative.extract(slots, slots)
            assert (vacuum / reference)**2 == compressed.det()
            assert (vacuum / reference)**4 <= (1 - 16 * b / (8 + b)**2)**len(slots)
            for size in (0, 2, 4):
                mark = rows[:size, :]
                columns = embed.row_join(mark.T)
                reduced = sp.diag(local_inverse, sp.zeros(size)) + columns.T * inverse * columns
                calculated = sp.expand(reference * pfaffian(reduced.expand()) / pfaffian(local_inverse))
                assert calculated == pfaffian(bordered(target, mark.T, sp.zeros(size)))
                if vacuum == 0 and calculated != 0:
                    assert sp.expand(calculated - source_blade(target, mark)) == 0
                    singular_mark = True
                if size == 2 and calculated != 0 and not reversed_mark:
                    reverse = mark[::-1, :]
                    assert sp.expand(calculated + source_blade(target, reverse)) == 0
                    reversed_mark = True
    assert singular_mark and reversed_mark


def check_real_profile():
    # Rational square roots ensure the identities hold in Q exactly.
    fractions = sp.diag(sp.Rational(9, 25), sp.Rational(9, 25), 1, 0)
    cross = sp.diag(sp.Rational(12, 25), sp.Rational(12, 25), 0, 0)
    identity = sp.eye(4)
    projection = fractions.row_join(cross).col_join(cross.row_join(identity - fractions))
    assert projection.H == projection**2 == projection
    relative = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0],
                          [0, 0, 0, sp.Rational(1, 2)], [0, 0, 0, 0]])
    physical = identity + fractions * (relative - identity)
    doubled = sp.eye(8) + projection * (sp.diag(relative, identity) - sp.eye(8))
    auxiliary = tuple(range(4, 8))
    for size in range(5):
        for left in combinations(range(4), size):
            for right in combinations(range(4), size):
                assert (doubled.extract(left + auxiliary, right + auxiliary).det()
                        == physical.extract(left, right).det())


def check_period():
    b = sp.Rational(1, 2592)
    exponent = 4 * b * (12 * 48**4) / (8 + b)**2
    assert exponent == sp.Rational(660451885056, 430023169)
    assert 1535 < exponent < 1536


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check_operators()
    check_real_profile()
    check_period()
    print('32 flips, 96 ordered cofactors, 70 dilation minors and period-48 exponent passed.')

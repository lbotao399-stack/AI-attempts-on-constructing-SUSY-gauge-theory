"""Exact four-phase sampling of two ordered Majorana pairs, including a zero branch."""

from itertools import combinations

import sympy as sp

from check_sparse_wilson_majorana_endpoint import pfaffian, source_blade

PHASES = (1, sp.I, -1, -sp.I)


def check(rotate_plane):
    unit = sp.eye(8)
    pair = sp.Matrix([[0, 1], [-1, 0]])
    charge = sp.diag(pair, pair, pair, pair)
    gamma = sp.diag(1, 1, 1, 1, -1, -1, -1, -1)
    matrix = sp.diag(1, 1, 1, 1, 2, 2, 3, 3)
    matrix[:2, 2:4] = matrix[2:4, :2] = sp.eye(2)
    matrix[:2, 4:6] = sp.diag(1, -1)
    matrix[4:6, :2] = -matrix[:2, 4:6]
    b = sp.Integer(2)
    donor = matrix + b * unit
    reference = pfaffian(charge * donor)
    masses = (sp.I, 1 - sp.I, 0, -b)
    target = matrix + sp.diag(*(m for m in masses for _ in range(2)))

    # The first source is a cross-chirality pair with a nonzero complex mark.
    u, v = sp.I * unit[:, 0], unit[:, 5]
    cross = charge.inv() * (u * v.T - v * u.T)
    # An oriented charge plane gives an exactly vanishing comparison at phase -1.
    left, right = unit[:, 2], unit[:, 3]
    if rotate_plane:
        left = (3 * left + 4 * unit[:, 1]) / 5
    same = charge.inv() * (left * right.T - right * left.T)
    rows = sp.Matrix.hstack(u, v, left, right).T
    assert (same == same.H) == (not rotate_plane)
    cross_cost = 0
    total = 0
    zero_branches = 0
    for z in PHASES:
        anti = z * cross - sp.conjugate(z) * cross.H
        assert anti.H == -anti and gamma * anti.H * gamma == anti
        positive = donor + b * anti
        native = pfaffian(charge * positive)
        assert native > 0
        cross_cost += native / (4 * b * reference)
        same_cost = 0
        for w in PHASES:
            perturbation = same.H * same + same * same.H + w * same + sp.conjugate(w) * same.H
            factor = same + sp.conjugate(w) * (same.H * same)
            assert (perturbation - factor * factor.H).expand() == sp.zeros(8)
            assert factor.rank() <= 2
            assert gamma * perturbation.H * gamma == perturbation
            # The derivative for a positive rank-two direction is a finite difference.
            saturated = pfaffian(charge * (positive + perturbation)) - native
            assert saturated >= 0
            same_cost += saturated / (4 * native)
            direct = (pfaffian(charge * (target + b * anti + perturbation))
                      - pfaffian(charge * (target + b * anti)))
            if saturated == 0:
                assert direct == 0
                zero_branches += 1
                continue
            # Extract every original charge-plane coefficient after saturation.
            absolute_weight = 0
            evaluated = 0
            for size in range(5):
                for chosen in combinations(range(4), size):
                    keep = [i for i in range(8) if i // 2 not in chosen]
                    base = charge * (matrix + b * anti)
                    coeff = (pfaffian((base + charge * perturbation).extract(keep, keep))
                             - pfaffian(base.extract(keep, keep)))
                    assert coeff >= 0
                    absolute_weight += b**size * coeff
                    evaluated += sp.prod(masses[i] for i in chosen) * coeff
            assert absolute_weight == saturated
            assert sp.expand(evaluated - direct) == 0
            assert sp.expand_complex(direct * sp.conjugate(direct)) <= saturated**2
            total += sp.conjugate(z * w) * direct / (16 * b)
        assert same_cost <= 2 / b
    assert cross_cost <= 2 / b and zero_branches == (0 if rotate_plane else 4)
    original = source_blade(charge * target, rows)
    assert original != 0
    assert sp.expand(total - original) == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check(rotate_plane=False)
    check(rotate_plane=True)
    print('32 phase pairs, 4 zero branches, a rotated plane and all surviving mass sectors passed.')

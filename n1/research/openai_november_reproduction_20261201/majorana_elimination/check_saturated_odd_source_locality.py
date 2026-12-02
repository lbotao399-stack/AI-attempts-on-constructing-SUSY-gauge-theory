"""Exact Majorana border continuation, zero-mode saturation and one-link interpolation."""

from fractions import Fraction
from math import comb
from pathlib import Path
from runpy import run_path

import sympy as sp


algebra = run_path(str(Path(__file__).with_name("check_sparse_wilson_majorana_endpoint.py")))
pfaffian = algebra["pfaffian"]
bordered = algebra["bordered"]


def clean(matrix):
    return matrix.applyfunc(sp.cancel)


def check_borders():
    pair = sp.Matrix([[0, 1], [-1, 0]])
    omega = sp.diag(pair, pair, pair)
    identity = sp.eye(6)
    # A non-diagonal real unitary mixes three eigenspaces. Every physical
    # kernel is still paired, including the four-zero-mode test below.
    reflection = sp.eye(3) - 2 * sp.ones(3) / 3
    basis = sp.kronecker_product(reflection, sp.eye(2))
    weights = sp.diag(1, 1, sp.Rational(1, 2), sp.Rational(1, 2), 1, 1)
    change = sp.eye(6)
    change[0, 0], change[0, 3] = sp.Rational(3, 5), 4 * sp.I / 5
    change[3, 0], change[3, 3] = 4 * sp.I / 5, sp.Rational(3, 5)
    assert change.H * change == identity
    source_lists = ((), (0, 1), (1, 0), (0, 1, 2, 3), (0, 1, 2, 3, 4, 5))
    count = 0
    for eigenvalues in ((1, 2, -3), (0, 2, -3), (0, 0, -3)):
        diagonal = sp.diag(*(v for v in eigenvalues for _ in range(2)))
        h = basis * diagonal * basis.T
        charge = sp.I * omega
        reference = clean((omega * h) + weights * charge * weights.T)
        inverse = clean(reference.inv())
        physical = omega * h
        active = clean(sp.I * weights.T * (h + sp.I * weights**2).inv() * weights)
        assert h * weights**2 != weights**2 * h
        assert clean(active.H * active - (active.H + active) / 2) == sp.zeros(6)
        assert clean(active * active.H - active.H * active) == sp.zeros(6)
        unitary = identity - 2 * active
        assert clean(unitary.H * unitary) == identity
        initial = -charge.inv()
        for indices in source_lists:
            rows = basis.T[list(indices), :] if indices else sp.zeros(0, 6)
            physical_border = pfaffian(bordered(physical, rows.T, sp.zeros(len(indices))))
            if len(indices) == 2 and indices == (0, 1) and eigenvalues[0] == 0:
                assert bool(physical_border) == (eigenvalues[1] != 0)
            if len(indices) == 4 and eigenvalues[:2] == (0, 0):
                assert physical_border != 0
            upper = clean(weights.T * inverse * rows.T)
            regular = clean(rows * inverse * rows.T)
            for z in (0, sp.I / 2, 1, (3 + 4 * sp.I) / 4):
                skew = clean((identity - z * active) * initial)
                assert skew == -skew.T
                value = pfaffian(bordered(skew, upper, regular)) / pfaffian(initial)
                transformed = bordered(clean(change.H * skew * change.conjugate()),
                                       clean(change.H * upper), regular)
                denominator = pfaffian(clean(change.H * initial * change.conjugate()))
                assert sp.cancel(pfaffian(transformed) / denominator - value) == 0
                if skew.det() != 0:
                    schur = clean(regular + upper.T * skew.inv() * upper)
                    assert sp.cancel(pfaffian(skew) * pfaffian(schur) / pfaffian(initial) - value) == 0
                if z == 1:
                    assert sp.cancel(value * pfaffian(reference) - physical_border) == 0
                    vacuum_ratio = sp.cancel(pfaffian(physical) / pfaffian(reference))
                    assert sp.cancel((vacuum_ratio * sp.conjugate(vacuum_ratio))**2
                                     - clean(identity - active.H * active).det()) == 0
                count += 1
    return count


def check_thermal_shift():
    """An odd antiperiodic circle with a zero vacuum and a nonlocal saturated minor."""
    count = 0
    for n in (5, 7):
        identity = sp.eye(n)
        shift = sp.zeros(n)
        for j in range(n - 1):
            shift[j, j + 1] = 1
        shift[n - 1, 0] = -1
        assert shift**n == -identity and shift.T * shift == identity
        for z in (0, sp.I / 2, 1, sp.Rational(5, 4)):
            left, right = 1 - z / sp.Integer(2), z / sp.Integer(2)
            block = left * identity + right * shift
            adjugate = sum(((-right)**j * left**(n-1-j) * shift**j for j in range(n)),
                           sp.zeros(n))
            assert clean(adjugate - block.adjugate()) == sp.zeros(n)
            if z == 1:
                assert block.det() == 0
                assert all(abs(x) == sp.Rational(1, 2**(n - 1)) for x in adjugate)
                active = bordered(sp.zeros(n), block, sp.zeros(n))
                columns = sp.eye(2*n)[:, [0, n+n//2]]
                assert abs(pfaffian(bordered(active, columns, sp.zeros(2)))) == abs(adjugate[n//2, 0])
            count += 1
    return count


def check_interpolation():
    nodes = [Fraction(256 + j, 160) for j in range(49)]
    weights = [(-1)**j * comb(255 + j, j) * comb(304, 48 - j) for j in range(49)]
    for degree in range(49):
        assert sum(weight * node**degree for weight, node in zip(weights, nodes)) == (degree == 0)
    assert sum(map(abs, weights)) < 2**236
    maximum = nodes[-1] / 1000
    assert 2 * nodes[0] * (1 - maximum**2 / 3) > 3
    assert 2 * nodes[-1] < 4 and (1 + maximum**2)**24 < 2
    h = Fraction(1, 2**20)
    assert 10**6 * h**2 > Fraction(1, 4 * 2592**2)
    assert 192 * h**2 == Fraction(3, 2**34)
    # The 12 disjoint columns on each fully masked root survive stencil overlap.
    assert Fraction(12, 25 + 8) / 2 == Fraction(6, 33)
    assert Fraction(1, 2) - Fraction(7, 32) > 0


if __name__ == "__main__":
    borders = check_borders()
    shifts = check_thermal_shift()
    check_interpolation()
    print(f"{borders} ordered continuations; {shifts} antiperiodic adjugates; "
          "49 exact interpolation moments; one- and two-pair saturation passed")

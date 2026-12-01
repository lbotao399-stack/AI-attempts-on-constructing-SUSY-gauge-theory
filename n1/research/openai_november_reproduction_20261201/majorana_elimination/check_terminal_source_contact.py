"""Exact terminal-source and unit-mass checks, including a singular fine field."""
from itertools import combinations
from math import comb
from pathlib import Path
import sys

import sympy as sp

packet = Path(__file__).resolve().parent
sys.path.insert(0, str(packet))
sys.path.insert(0, str(packet.parents[1] / "continuum_20261124"))
from check_november_qcd_saturation import wedge
from verify_all_slabs import C, pfaffian


def even_blades(size):
    for count in range(0, size + 1, 2):
        for indices in combinations(range(size), count):
            yield sum(1 << j for j in indices), list(indices)


def coefficients(matrix):
    return {mask: pfaffian(matrix.extract(slots, slots))
            for mask, slots in even_blades(matrix.rows)}


def check_removal():
    spin_pair = sp.Matrix([[0, 1], [-1, 0]])
    contact = sp.diag(spin_pair / 3, 2 * spin_pair / 5)
    rows = sp.Matrix([[1, 0, 0, 2], [0, 1, 1, 0],
                      [1, 0, 0, -1], [0, 1, -2, 0]]) / 12
    for amplitude in (-sp.Rational(1, 5), 0, sp.Rational(1, 5)):
        fine = sp.diag(amplitude * spin_pair, 2 * spin_pair)
        full = {}
        bare = {}
        for mask, slots in even_blades(4):
            cross = rows[slots, :]
            def bordered(noise):
                top = fine.row_join(cross.T)
                bottom = (-cross).row_join(noise)
                return pfaffian(top.col_join(bottom))
            full[mask] = bordered(contact.extract(slots, slots))
            bare[mask] = bordered(sp.zeros(len(slots)))
        restored = wedge(coefficients(-contact), full)
        assert all(restored.get(mask, 0) == value for mask, value in bare.items())
        if amplitude:
            covariance = rows * fine.inv() * rows.T
            for mask, coefficient in coefficients(covariance).items():
                assert bare[mask] == pfaffian(fine) * coefficient
        else:
            assert bare[0] == 0 and bare[15] != 0
    low, high = sp.Rational(1, 3), sp.Rational(4, 9)
    mean = (low + high) / 2
    low_moments = coefficients(sp.diag(low*spin_pair, low*spin_pair))
    high_moments = coefficients(sp.diag(high*spin_pair, high*spin_pair))
    mixed = {mask: (value + high_moments[mask]) / 2 for mask, value in low_moments.items()}
    result = wedge(coefficients(sp.diag(-mean*spin_pair, -mean*spin_pair)), mixed)
    assert result == {0: 1, 15: (high-low)**2 / 4}
    print("24 source coefficients, singular top and mean-contact variance passed")


def check_odd_reflection():
    # Each half uses three distinct coordinates. Only the middle cross bond
    # survives the chosen diagonal blocks, including its orientation.
    path = sp.symbols("t")
    covariance = sp.zeros(6)
    for left, right, value in ((0, 1, sp.Rational(1, 4)), (4, 5, sp.Rational(1, 5)),
                               (2, 3, path/100), (0, 3, path/200)):
        covariance[left, right] = value
        covariance[right, left] = -value
    from check_averaged_signed_norm import pfaffian as expand_pfaffian
    full = expand_pfaffian(covariance, tuple(range(6)))
    assert full.subs(path, 0) == 0 and sp.diff(full, path) == sp.Rational(1, 2000)
    assert 2 * (3**2) * sp.Rational(9, 16)**2 == sp.Rational(729, 128) < 6
    print("Separated odd Pfaffian and uniform cross-pair constant passed")


def check_mass_test():
    identity = sp.eye(12)
    charge = sp.kronecker_product(C, sp.eye(3))
    direction = sp.Matrix([1, 2, -1])
    color_contact = 3 * sp.eye(3) / 8 + direction * direction.T / 120
    contact = sp.kronecker_product(sp.eye(4), color_contact)
    rows = sp.kronecker_product(sp.eye(4), sp.Matrix([[1, 1, 0], [0, 1, 0],
                                                      [0, 1, 1]]) / 9)
    inverse = contact.inv()
    assert rows * contact != contact * rows
    for mass in (0, sp.Rational(2, 7)):
        fine = sp.kronecker_product(sp.eye(4), sp.diag(mass, 1, 3))
        top = (-charge * (fine + rows.T * inverse * rows)).row_join(charge * rows.T * inverse)
        bare = pfaffian(-charge * fine) / pfaffian(charge)
        for test in (0, 1):
            bottom = (charge * inverse * rows).row_join(-charge * (inverse + test * identity))
            joint = pfaffian(top.col_join(bottom)) / (pfaffian(charge) * pfaffian(-charge * inverse))
            shift = identity + test * contact
            pinned = fine + test * rows.T * shift.inv() * rows
            read = sp.sqrt(shift.det()) * pfaffian(-charge * pinned) / pfaffian(charge)
            assert joint == read
            if test:
                assert read > 0 and read >= (sp.Rational(4, 3)**6) * bare
            else:
                assert read == bare
        print("24-generator mass test at fine Pfaffian", bare, "passed")


def check_mass_disk():
    # Parameterize the slit-disk barrier by its exterior-circle variable.
    for radius in (sp.Rational(5, 4), sp.Rational(3, 2), sp.Integer(4)):
        for tangent in (sp.Rational(1, 2), sp.Rational(2, 3), sp.Integer(3)):
            unit = (1 + sp.I*tangent)/(1 - sp.I*tangent)
            point = radius * unit
            z = sp.expand_complex((point+1)**2/(4*point))
            assert sp.simplify(abs(z) + abs(z-1) - (radius + 1/radius)/2) == 0
    assert sp.Rational(4, 512) < sp.Rational(1, 96)
    assert sp.Rational(20, 30) == sp.Rational(2, 3)
    print("One-sided mass disk, nine ellipse identities and derivative-order threshold passed")


if __name__ == "__main__":
    check_removal()
    check_mass_test()
    check_odd_reflection()
    check_mass_disk()
    for pairs in range(1, 65):
        for degree in range(1, pairs + 1):
            assert (comb(2*pairs, 2*degree) * comb(pairs, degree) * sp.factorial(degree)**2
                    <= (2*pairs**3)**degree)
    print("2080 blade-count inequalities passed")

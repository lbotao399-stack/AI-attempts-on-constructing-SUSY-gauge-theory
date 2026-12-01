"""Exact original Wilson--Majorana saturation checks; no floating point.

This checks the finite polynomial identities used by majorana_bare_pressure.md.
It does not integrate the compact gauge field, prove reflection positivity,
or test an interacting continuum limit. Every four-spinor/adjoint-color entry
is retained. Saturation is an insertion in the original Grassmann algebra.
"""
from __future__ import annotations

import json
from math import comb, factorial

import sympy as s
from sympy.physics.matrices import msigma
from sympy.polys.domains import QQ_I


def pfaffian(matrix):
    """Exact first-pair elimination, including a singular return value."""
    assert matrix == -matrix.T
    data = [[QQ_I.from_sympy(s.expand(x)) for x in row]
            for row in matrix.tolist()]
    result = QQ_I.one
    while data:
        size = len(data)
        assert size % 2 == 0
        pivot = next((j for j in range(1, size) if data[0][j]), None)
        if pivot is None:
            return s.S.Zero
        if pivot != 1:
            data[1], data[pivot] = data[pivot], data[1]
            for row in data:
                row[1], row[pivot] = row[pivot], row[1]
            result = -result
        entry = data[0][1]
        result *= entry
        for i in range(2, size):
            for j in range(i + 1, size):
                data[i][j] += (data[0][j] * data[1][i]
                               - data[0][i] * data[1][j]) / entry
                data[j][i] = -data[i][j]
        data = [row[2:] for row in data[2:]]
    return QQ_I.to_sympy(result)


def rotation(w, x, y, z):
    """Adjoint SU(2) rotation from a rational quaternion representative."""
    w, x, y, z = map(s.Integer, (w, x, y, z))
    length = w*w + x*x + y*y + z*z
    return s.Matrix([
        [length-2*y*y-2*z*z, 2*(x*y-w*z), 2*(x*z+w*y)],
        [2*(x*y+w*z), length-2*x*x-2*z*z, 2*(y*z-w*x)],
        [2*(x*z-w*y), 2*(y*z+w*x), length-2*x*x-2*y*y],
    ]) / length


epsilon = s.Matrix([[0, 1], [-1, 0]])
gamma0 = s.diag(1, 1, -1, -1)
gamma = [s.BlockMatrix([[s.zeros(2), s.I*msigma(i)],
                       [-s.I*msigma(i), s.zeros(2)]]).as_explicit()
         for i in (1, 2, 3)]
charge = s.BlockMatrix([[s.zeros(2), epsilon],
                       [epsilon, s.zeros(2)]]).as_explicit()
charge_site = s.kronecker_product(charge, s.eye(3))


def wilson(spatial_links, temporal_links, masses):
    """One spatial site, all spin/color modes, periodic space, thermal time.

    Temporal and spatial link matrices are independent compact adjoint links.
    Adding both oriented contributions also covers a two-slice time circle.
    """
    extent = len(spatial_links)
    assert len(temporal_links) == len(masses) == extent
    result = s.zeros(12*extent)
    for time, links in enumerate(spatial_links):
        diagonal = (masses[time]+4)*s.eye(12)
        for spin, link in zip(gamma, links):
            diagonal -= (s.kronecker_product(s.eye(4)-spin, link)
                         + s.kronecker_product(s.eye(4)+spin, link.T))/2
        result[12*time:12*(time+1), 12*time:12*(time+1)] += diagonal
        following = (time+1) % extent
        seam = -1 if following == 0 else 1
        forward = -seam*s.kronecker_product(s.eye(4)-gamma0,
                                           temporal_links[time])/2
        backward = -seam*s.kronecker_product(s.eye(4)+gamma0,
                                            temporal_links[time].T)/2
        result[12*time:12*(time+1), 12*following:12*(following+1)] += forward
        result[12*following:12*(following+1), 12*time:12*(time+1)] += backward
    charge_full = s.kronecker_product(s.eye(extent), charge_site)
    result = charge_full*result
    assert result == -result.T
    return result, charge_full


def oriented(matrix, charge_full):
    return s.cancel(pfaffian(matrix)/pfaffian(charge_full))


def saturated(matrix, charge_full, times):
    """Coefficient of the complete original normalized slice saturations."""
    keep = [j for j in range(matrix.rows) if j//12 not in times]
    return oriented(matrix.extract(keep, keep), charge_full.extract(keep, keep))


def spatial_value(links, mass):
    diagonal = (mass+4)*s.eye(12)
    for spin, link in zip(gamma, links):
        diagonal -= (s.kronecker_product(s.eye(4)-spin, link)
                     + s.kronecker_product(s.eye(4)+spin, link.T))/2
    return oriented(charge_site*diagonal, charge_site)


def main():
    assert charge.T == -charge and charge.det() == 1
    for spin in [gamma0]+gamma:
        assert spin == spin.H and spin*spin == s.eye(4)
        assert charge*spin == -spin.T*charge
    assert (-charge*gamma0).det() == 1
    assert (-1)**(12*11//2) == 1
    assert pfaffian(charge_site) == -1

    rows = [
        [rotation(4, 1, 0, 0), rotation(5, 0, 1, 0), rotation(7, 0, 0, 1)],
        [rotation(3, 1, 1, 0), rotation(4, 0, 1, 1), rotation(5, 1, 0, 1)],
    ]
    for links in rows:
        for link in links:
            assert link.T*link == s.eye(3) and link.det() == 1
        assert links[0]*links[1] != links[1]*links[0]
    records = []
    for extent in (2, 4):
        spatial = [rows[t % 2] for t in range(extent)]
        temporal = [rotation(4+t, 1, 0, 1) for t in range(extent)]
        for mass in (s.Rational(-1, 2592), s.S.Zero, s.Rational(1, 2592)):
            matrix, charge_full = wilson(spatial, temporal, [mass]*extent)
            alternate = saturated(matrix, charge_full, set(range(1, extent, 2)))
            product = s.prod(spatial_value(spatial[t], mass)
                             for t in range(0, extent, 2))
            assert alternate == product
            assert alternate.is_real and alternate >= (1+mass)**(3*extent)
            assert saturated(matrix, charge_full, set(range(extent))) == 1
            # Different temporal holonomy cannot affect these full saturated coefficients.
            changed, changed_charge = wilson(spatial, [s.eye(3)]*extent,
                                             [mass]*extent)
            assert saturated(changed, changed_charge,
                             set(range(1, extent, 2))) == alternate
            records.append({
                "time_extent": extent,
                "majorana_dimension": 12*extent,
                "mass": str(mass),
                "full_signed_pfaffian": str(oriented(matrix, charge_full)),
                "alternating_saturation": str(alternate),
                "spatial_factorization": True,
                "onsite_orientation": True,
                "saturation_lower_bound": str((1+mass)**(3*extent)),
                "all_saturated": "1",
                "temporal_holonomy_independence": True,
            })

    # A genuine full physical Wilson background with zero uninserted Pfaffian.
    spatial = [[s.eye(3)]*3 for _ in range(2)]
    temporal = [s.eye(3), rotation(0, 1, 0, 0)]
    matrix, charge_full = wilson(spatial, temporal, [s.S.Zero]*2)
    assert oriented(matrix, charge_full) == 0
    assert saturated(matrix, charge_full, {1}) == 1
    singular_control = {
        "majorana_dimension": matrix.rows,
        "rank": matrix.rank(),
        "full_signed_pfaffian": "0",
        "alternating_saturation": "1",
        "rejected_inference": "The gauge-integrated pressure bound is not a pointwise Pfaffian bound.",
    }

    # Six mass differentiations at one whole site equal its complete saturation.
    # Finite differences recover the degree-six coefficient exactly, with no inverse.
    coefficient_checks = []
    for case in ("noncommuting", "singular"):
        if case == "noncommuting":
            spatial = rows
            temporal = [rotation(4, 1, 0, 1), rotation(5, 0, 1, 1)]
            mass = s.Rational(-1, 2592)
        else:
            spatial = [[s.eye(3)]*3 for _ in range(2)]
            temporal = [s.eye(3), rotation(0, 1, 0, 0)]
            mass = s.S.Zero
        values = []
        for shift in range(7):
            matrix, charge_full = wilson(spatial, temporal, [mass+shift, mass])
            values.append(oriented(matrix, charge_full))
        coefficient = s.cancel(sum((-1)**(6-j)*comb(6, j)*values[j]
                                   for j in range(7))/factorial(6))
        matrix, charge_full = wilson(spatial, temporal, [mass, mass])
        expected = saturated(matrix, charge_full, {0})
        assert coefficient == expected
        coefficient_checks.append({"case": case,
                                   "sixth_difference_divided_by_720": str(coefficient),
                                   "full_source_saturation_coefficient": str(expected)})

    free_checks = []
    for extent in (1, 2, 3, 4):
        mass = s.Rational(-1, 2592)
        matrix, charge_full = wilson([[s.eye(3)]*3 for _ in range(extent)],
                                     [s.eye(3)]*extent, [mass]*extent)
        actual = oriented(matrix, charge_full)
        expected = ((1+mass)**extent+1)**6
        assert actual == expected
        free_checks.append({"time_extent": extent, "majorana_dimension": 12*extent,
                            "exact_value": str(actual), "formula_checked": True})

    print(json.dumps({
        "scope": "Exact finite original Wilson--Majorana identities; no gauge integration or continuum theorem is computed.",
        "sympy_version": s.__version__,
        "noncommuting_backgrounds": records,
        "singular_background_control": singular_control,
        "mass_contact_checks": coefficient_checks,
        "free_thermal_checks": free_checks,
        "passed": True,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

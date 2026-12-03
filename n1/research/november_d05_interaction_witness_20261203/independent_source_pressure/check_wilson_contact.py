"""Exact four-direction Wilson contact with the original twelve Majorana components.

Use the project's pinned Gaussian-rational Wilson and Pfaffian routines on a
one-site spatial torus with an antiperiodic temporal circle. This checks the
action derivative independently of the inverse formula by polynomial sampling.
"""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path

import sympy as sp


def load_source():
    path = (Path(__file__).resolve().parents[2] / "november_majorana_transfer_20261201"
            / "verify_majorana_saturation.py")
    spec = spec_from_file_location("wilson_fixture", path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def directions(source, space, time):
    eye4 = sp.eye(4)
    length = len(time)
    temporal = sp.zeros(12 * length)
    for t, link in enumerate(time):
        following = (t + 1) % length
        sign = -1 if following == 0 else 1
        row = slice(12*t, 12*(t+1))
        column = slice(12*following, 12*(following+1))
        temporal[row, column] += sign * sp.kronecker_product(
            (eye4 - source.gamma0) / 2, link)
        temporal[column, row] += sign * sp.kronecker_product(
            (eye4 + source.gamma0) / 2, link.T)
    shifts = [temporal]
    for i, gamma in enumerate(source.gamma):
        blocks = [sp.kronecker_product((eye4 - gamma)/2, links[i])
                  + sp.kronecker_product((eye4 + gamma)/2, links[i].T)
                  for links in space]
        shifts.append(sp.diag(*blocks))
    return shifts


def norm_squared(matrix):
    return sp.expand_complex(sum((entry * sp.conjugate(entry)
                                  for entry in matrix), sp.S.Zero)).expand()


def main():
    source = load_source()
    rotation = source.rotation
    x = rotation(1, 1, 0, 0)
    y = rotation(1, 0, 1, 0)
    z = rotation(1, 0, 0, 1)
    assert x*y != y*x
    geometries = [
        ([[x, y, z]], [rotation(1, 1, 1, 1)]),
        ([[x, y, z], [y, z, x]], [z, y])
    ]
    cases = 0
    for space, time in geometries:
        extent = len(time)
        shifts = directions(source, space, time)
        identity = sp.eye(12 * extent)
        for shift in shifts:
            assert shift.H * shift == identity
        hopping = sum(shifts, sp.zeros(identity.rows))
        pair_defect = sum(((u-v).H*(u-v) for u, v in combinations(shifts, 2)),
                          sp.zeros(identity.rows))
        assert pair_defect == 16*identity - hopping.H*hopping
        # A complete local profile at t=0, including all spin/color rows.
        mark = sp.diag(*([1]*12 + [0]*(12*(extent-1))))
        for mass in (sp.Rational(-1,2592), sp.S.Zero, sp.Rational(1,2592)):
            b = 4 + mass
            skew, charge = source.wilson(space, time, [mass]*extent)
            dirac = b*identity - hopping
            assert charge*dirac == skew
            gamma5_site = source.gamma0
            for gamma in source.gamma:
                gamma5_site = gamma5_site * gamma
            gamma5 = sp.kronecker_product(sp.eye(extent), gamma5_site, sp.eye(3))
            axial = mark * gamma5
            assert axial.trace() == 0 and axial.T*charge == charge*axial
            kinetic = (dirac-dirac.H)/2
            wilson = (dirac+dirac.H)/2 - mass*identity
            ward = axial*dirac + dirac*axial
            assert ward == (kinetic*mark - mark*kinetic + wilson*mark
                            + mark*wilson + 2*mass*mark)*gamma5
            p = source.oriented(skew, charge)
            assert p != 0
            cofactor = (p*dirac.inv(method="DM")).applyfunc(sp.expand_complex)
            assert sp.expand((cofactor*ward).trace()) == 0
            assert (dirac*cofactor - p*identity).applyfunc(sp.expand) == sp.zeros(identity.rows)
            # Exact 7-point derivative of a degree-six local mass polynomial.
            values = []
            for shift in range(-3,4):
                values.append(source.oriented(skew + shift*charge*mark, charge))
            coefficients = (-1, 9, -45, 0, 45, -9, 1)
            response = sum(k*y for k, y in zip(coefficients, values)) / 60
            assert sp.expand((cofactor*mark).trace()/2 - response) == 0
            marked = cofactor*mark
            first = (b*b-16)*norm_squared(marked)
            second = sum(norm_squared((u-v)*marked) for u,v in combinations(shifts, 2))
            assert sp.cancel(4*b*p*response - 12*p*p - first - second) == 0
            if mass >= 0:
                assert p > 0 and response >= 6*p/(b+4) >= 3*p/b
            cases += 1
    print(f"PASS: {cases} exact signed Wilson field/mass cases, 2 AP geometries,"
          " 42 independent local Pfaffian values, six directional pairs, axial Jacobian/contacts.")


if __name__ == "__main__":
    main()

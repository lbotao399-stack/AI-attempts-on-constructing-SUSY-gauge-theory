"""Exact two-slice spin/color checks for the finite-volume Wilson probe."""

import sympy as sp


def rotation(cosine, sine, plane):
    matrix = sp.eye(3)
    first, second = plane
    matrix[first, first] = matrix[second, second] = cosine
    matrix[first, second] = -sine
    matrix[second, first] = sine
    return matrix


def main():
    # A noncentral fundamental temporal holonomy with squared half-trace 16/25.
    temporal_holonomy = rotation(sp.Rational(7, 25), sp.Rational(24, 25), (0, 1))
    temporal_shift = sp.zeros(6)
    temporal_shift[:3, 3:] = sp.eye(3)
    temporal_shift[3:, :3] = -temporal_holonomy  # original thermal seam
    spatial_holonomy = rotation(sp.Rational(3, 5), sp.Rational(4, 5), (0, 1))
    spatial_defect = rotation(sp.Rational(3, 5), sp.Rational(4, 5), (1, 2))
    flat_spatial_shift = sp.diag(spatial_holonomy, spatial_holonomy)
    curved_spatial_shift = sp.diag(spatial_holonomy, spatial_defect)
    gamma0 = sp.diag(1, 1, -1, -1)
    gamma1 = sp.Matrix.vstack(sp.Matrix.hstack(sp.zeros(2), sp.eye(2)),
                              sp.Matrix.hstack(sp.eye(2), sp.zeros(2)))
    identity = sp.eye(4)
    source = sp.kronecker_product(sp.Matrix([0, 0, 1, 0, 0, sp.I]), identity)
    assert source.H * source == 2 * identity
    mass = -sp.Rational(1, 3000)
    assert abs(mass) < sp.Rational(1, 2592)
    assert sp.kronecker_product(temporal_shift, identity) * source == sp.I * source
    # Other spatial shifts are identity on this one-cell spatial torus.
    for spatial_shift, is_flat in [(flat_spatial_shift, True), (curved_spatial_shift, False)]:
        wilson = mass * sp.eye(24)
        for shift, gamma in [(temporal_shift, gamma0), (spatial_shift, gamma1)]:
            wilson += sp.kronecker_product(sp.eye(6) - (shift+shift.H)/2, identity)
            wilson += sp.kronecker_product((shift-shift.H)/2, gamma)
        inverse = wilson.inv()
        projected = (source.H * inverse * source).applyfunc(sp.expand)
        row_defect = source.H * (wilson - mass*sp.eye(24)) - (identity + sp.I*gamma0)*source.H
        row_defect = row_defect.applyfunc(sp.expand)
        assert (row_defect == sp.zeros(4, 24)) == is_flat
        denominator = sp.re(sp.trace(sp.I*gamma0*projected))
        correction = sp.re(sp.trace(sp.I*gamma0*row_defect*inverse*source))
        assert denominator != 0
        assert sp.re(sp.trace(projected))/denominator - 1 == mass + correction/denominator
        assert sp.trace(sp.I*gamma0*(source.H*source)) == 0
        if is_flat:
            expected = 2*((mass + 1)*identity - sp.I*gamma0)/((mass + 1)**2 + 1)
            assert (projected - expected).applyfunc(sp.expand) == sp.zeros(4)
            assert correction == 0
        else:
            assert correction != 0
    print('Verified exact flat mass, thermal seam, full contact, and nonzero curved correction.')


if __name__ == '__main__':
    main()

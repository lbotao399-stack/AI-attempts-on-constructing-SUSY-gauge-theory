"""Exact algebraic replay for the compensated low-band and gap bounds."""

from itertools import product

from sympy import Matrix, Rational, diag, eye, zeros


def pair(slope):
    return Matrix([[slope**2, slope], [-slope, slope**2]]) / (1 + slope**2)


def determinant_tests():
    rotation_ab = Matrix([[3, 4, 0], [-4, 3, 0], [0, 0, 5]]) / 5
    rotation_ac = Matrix([[5, 0, 12], [0, 13, 0], [-12, 0, 5]]) / 13
    frames = (eye(3), rotation_ab * rotation_ac, rotation_ac * rotation_ab)
    checks = 0
    for slopes, frame, t, cutoff in product(
        ((0, 1, 3), (0, 0, 1), (0, 0, 0), (1, 1, 2), (Rational(1, 500), 1, 4)),
        frames,
        (Rational(1, 5), Rational(1, 25)),
        (Rational(1, 4), Rational(1, 2)),
    ):
        rows = Matrix.vstack(*(Matrix.hstack(*(frame[i, j] * eye(2) for j in range(3)))
                               for i in range(2)))
        chosen = tuple(pair(slope) for slope in slopes)
        fine = diag(*chosen)
        shifted_blocks = tuple(block + block.H * block / t for block in chosen)
        shifted = diag(*shifted_blocks)
        zero = diag(*(int(slope == 0) * eye(2) for slope in slopes))
        zero_gram = rows * zero * rows.H
        dimension = zero.rank()
        pivot = shifted + t * rows.H * rows
        if zero_gram.rank() < dimension:
            assert pivot.det() == 0
            checks += 1
            continue
        assert pivot.det() != 0
        image_det = zero_gram.charpoly().all_coeffs()[dimension]
        assert dimension % 2 == 0
        basis = Matrix.hstack(*zero_gram.nullspace()) if dimension < 4 else zeros(4, 0)
        full_inverse = diag(*(block.inv() if block.det() else zeros(2) for block in shifted_blocks))
        low_inverse = diag(*(
            block.inv() if slope and slope**2 <= cutoff**2 * (1 + slope**2) else zeros(2)
            for slope, block in zip(slopes, shifted_blocks)
        ))
        if basis.cols:
            read = (basis.H * basis).inv() * basis.H * rows
            full = eye(basis.cols) + t * read * full_inverse * rows.H * basis
            low = eye(basis.cols) + t * read * low_inverse * rows.H * basis
            response = (1 + t) * (eye(4) - t * rows * pivot.inv() * rows.H)
            assert response * basis == (1 + t) * basis * full.inv()
            assert response * zero_gram == zeros(4)
            factor = (1 + (t / cutoff)**2)**basis.cols
            assert abs(low.det()) / factor <= abs(full.det()) <= abs(low.det()) * factor
            full_det = full.det()
        else:
            assert rows * pivot.inv() * rows.H == eye(4) / t
            full_det = 1
        bare_nonzero_det = 1
        for block in chosen:
            if block.det():
                bare_nonzero_det *= block.det()
        compensator_squared = (eye(6) + fine.H / t).det()
        assert abs(pivot.det()) / compensator_squared == abs(
            bare_nonzero_det * t**dimension * image_det * full_det
        )
        assert abs(pivot.det()) <= compensator_squared * (1 + t)**4
        checks += 1
    return checks


def resonance_tests():
    checks = 0
    for t, u in product((Rational(1, 20), Rational(1, 2), Rational(1)),
                        (Rational(i, 128) for i in range(129))):
        x_squared = t**2 * u**2 / (1 + t**2 * u**2)
        actual = (x_squared + (t / (1 + t))**2 * (1 - x_squared)) / t**2
        assert actual == (u**2 + (1 + t)**-2) / (1 + t**2 * u**2)
        assert Rational(1, 8) <= actual <= 2
        assert u**2 / 2 <= x_squared / t**2 <= u**2
        for j in range(9):
            if x_squared <= t**2 / 2**(2 * j):
                assert u**2 * 2**(2 * j) <= 2
        checks += 1
    return checks


if __name__ == "__main__":
    print(f"PASS {determinant_tests() + resonance_tests()} exact low-band and resonance cases")

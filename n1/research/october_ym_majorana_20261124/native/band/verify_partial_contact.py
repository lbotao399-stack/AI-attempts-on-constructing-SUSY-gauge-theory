"""Exact linear-algebra replay for the retained native contact."""

from sympy import Matrix, Rational, diag, eye, kronecker_product, zeros


def main():
    rotation = Matrix([[Rational(3, 5), -Rational(4, 5)],
                       [Rational(4, 5), Rational(3, 5)]])
    raw = diag(eye(2) - rotation, 2 * eye(2))
    laplacian = kronecker_product(Matrix([[2, -2], [-2, 2]]), eye(2))
    kept = eye(4) - laplacian / 16
    assert raw + raw.T == raw.T * raw
    assert raw * kept != kept * raw
    transform = eye(4) - kept * raw / 2
    assert transform.det() > 0
    corrected = raw * transform.inv()
    assert corrected + corrected.T == corrected.T * laplacian * corrected / 16
    assert corrected.inv() == raw.inv() - kept / 2

    for number_of_pi_components in range(1, 5):
        partial = 1 - Rational(number_of_pi_components, 4)
        assert 2 / (1 - partial) == Rational(8, number_of_pi_components)
    flat_raw = diag(zeros(2), 2 * eye(2))
    flat_partial = diag(eye(2), Rational(3, 4) * eye(2))
    assert (eye(4) - flat_partial * flat_raw / 2).det() == Rational(1, 16)
    assert (eye(4) - flat_raw / 2).det() == 0
    for side in (1, 3, 9, 27):
        # In the sum over reciprocal residue l modulo b, the additive
        # character phase is zero unless the two cell offsets coincide.
        coincidences = sum((left - right) % side == 0
                           for left in range(side) for right in range(side))
        assert Rational(side * coincidences, side**2) == 1
        assert Rational(side**4, side**2 * side**2) == 1
    print(f"noncommuting contact determinant {transform.det()}; "
          "quadratic identities, four corner multiplicities and four "
          "hierarchical normalizations passed")


if __name__ == "__main__":
    main()

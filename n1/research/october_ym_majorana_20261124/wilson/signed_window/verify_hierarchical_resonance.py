"""Exact zero-momentum Wilson identities with the actual thermal color seam."""

from sympy import I, Matrix, Rational, diag, eye, kronecker_product, zeros


def main():
    sx = Matrix([[0, 1], [1, 0]])
    sy = Matrix([[0, -I], [I, 0]])
    sz = diag(1, -1)
    gammas = [kronecker_product(sx, p) for p in (sx, sy, sz)]
    gamma_time = kronecker_product(sy, eye(2))
    parameter = Rational(1, 257)
    cosine = (1 - parameter**2) / (1 + parameter**2)
    sine = 2 * parameter / (1 + parameter**2)
    mass = cosine - 1
    assert -Rational(1, 2592) < mass < 0
    r1 = Matrix([[1, 0, 0], [0, cosine, -sine], [0, sine, cosine]])
    r2 = Matrix([[cosine, 0, sine], [0, 1, 0], [-sine, 0, cosine]])
    spatial_wilson = eye(3) * 2 - (r1 + r1.T + r2 + r2.T) / 2
    spatial_dirac = kronecker_product(spatial_wilson, eye(4))
    for rotation, gamma in zip((r1, r2), gammas):
        spatial_dirac += kronecker_product((rotation - rotation.T) / 2, gamma)
    assert spatial_wilson == (1 - cosine) * diag(1, 1, 2)
    zero_spinors = Matrix.vstack(eye(4), gammas[0] * gammas[1], zeros(4))
    a = spatial_dirac + mass * eye(12)
    assert a * zero_spinors == a.H * zero_spinors == zeros(12, 4)
    shift_time = zeros(9)
    shift_time[:3, 3:6] = eye(3)
    shift_time[3:6, 6:9] = eye(3)
    shift_time[6:9, :3] = diag(1, 1, -1)
    full = kronecker_product(eye(3), a)
    full += kronecker_product(eye(9) - (shift_time + shift_time.T) / 2, eye(4))
    full += kronecker_product((shift_time - shift_time.T) / 2, gamma_time)
    constant_zero = Matrix.vstack(zero_spinors, zero_spinors, zero_spinors)
    assert full * constant_zero == full.H * constant_zero == zeros(36, 4)
    assert full.to_DM().rank() == 32
    forest = (eye(3) + r1 + r1**2) * (eye(3) + r2 + r2**2) / 9
    assert forest.det() == ((1 + 2 * cosine) / 3) ** 4
    assert (kronecker_product(forest, eye(4)) * zero_spinors).rank() == 4
    print("PASS: two rotations, full thermal Wilson kernel, four zero modes, rank-four forest residue")


if __name__ == "__main__":
    main()

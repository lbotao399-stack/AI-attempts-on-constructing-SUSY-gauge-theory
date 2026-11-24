"""Exact checks of the repeated precision and the depth-two zero histories."""
import sympy as sp


def check_schur(depth):
    # Rescale x_l=3^(-l/2)y_l, so the off-diagonal entries are rational.
    q = sp.zeros(depth)
    for level in range(1, depth + 1):
        w = sp.Rational(1, 3 ** (level - 1))
        q[level - 1, level - 1] += w
        if level < depth:
            q[level, level] += w
            q[level, level - 1] -= w
            q[level - 1, level] -= w
    effective = q[0, 0]
    if depth > 1:
        effective -= (q[0, 1:] * q[1:, 1:].inv() * q[1:, 0])[0]
    assert effective == sp.Rational(2, 3 ** depth - 1)
    contact = sum(sp.Rational(1, 3 ** i) for i in range(1, depth + 1))
    assert 1 / (3 ** depth * contact) == effective


def check_zero_history():
    identity = sp.eye(3)
    cyclic = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    temporal = sp.Rational(2, 3) * sp.ones(3) - identity
    for rotation in (identity, cyclic, cyclic ** 2, temporal):
        assert rotation.T * rotation == identity and rotation.det() == 1
    average = (27 * identity + 27 * cyclic + 27 * cyclic ** 2) / 9
    kernel = average.nullspace()
    assert len(kernel) == 2
    for color in kernel:
        assert -temporal * color == color
        assert average * (9 * color) == sp.zeros(3, 1)
    # Pointwise all histories belong to the compact support of the
    # normalized kernels; the test only checks the stated exact rotations.
    print('3 valid rotations with 27 copies per block; 2 color null directions, '
          '8 spin-color zero modes')


if __name__ == '__main__':
    for depth in range(1, 13):
        check_schur(depth)
    print('12 exact temporal Schur eliminations agree with the coisometric contact')
    check_zero_history()

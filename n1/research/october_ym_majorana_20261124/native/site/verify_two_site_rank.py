"""Exact projected free skew matrix with twelve zero modes at two sites."""

import sympy as sp


def main():
    # Fourier sum/difference of the two site rows; qq, qd are arbitrary
    # skew/cross terms. The difference's free noncontact self-pairing is zero.
    eye = sp.eye(12)
    zero = sp.zeros(12)
    plane = sp.Matrix([[0, 1], [-1, 0]])
    qq = sp.diag(*[plane]*6)
    qd = sp.diag(*range(1, 13))
    leading = zero.row_join(-2*eye).col_join((2*eye).row_join(qq))
    assert leading.inv()[12:, 12:] == zero
    terminal = zero.row_join(-2*eye).row_join(zero)
    terminal = terminal.col_join((2*eye).row_join(qq).row_join(qd))
    terminal = terminal.col_join(zero.row_join(-qd.T).row_join(zero))
    assert terminal.T == -terminal and terminal.rank() == 24
    assert (terminal.rows - terminal.rank())//2 == 6
    a, b = sp.symbols('a b', nonzero=True)
    # k -> -k conjugates the two unit-modulus row phases; the multiplier is even.
    weight = (a-b)*(a**-1-b**-1)
    assert sp.expand(weight-weight.subs({a: 1/a, b: 1/b}, simultaneous=True)) == 0
    print('PASS: even difference-row weight, 12-dimensional null space and sixth-order Pfaffian loss.')


if __name__ == '__main__':
    main()

"""Rigorous complex-ball certificate for the negative-slice overlap block.

Run with Python and python-flint. The finite input is the spatial (pi,0,0)
Fourier sector of the complete 6^4, massless, thermal adjoint overlap.
"""
from flint import acb, acb_mat, arb, ctx

PERIOD = 6
SPINS = 4
COLORS = 3


def color_rotation(axis, angle):
    """Adjoint of exp(-i angle sigma_axis), in the oriented Pauli basis."""
    cos = (2 * angle).cos()
    sin = (2 * angle).sin()
    result = acb_mat(3, 3)
    first, second = (axis + 1) % 3, (axis + 2) % 3
    result[axis, axis] = 1
    result[first, first] = result[second, second] = cos
    result[first, second] = -sin
    result[second, first] = sin
    return result


def wilson_matrix(pulse):
    imaginary = acb(0, 1)
    gamma = [
        [[0,0,0,-imaginary],[0,0,-imaginary,0],[0,imaginary,0,0],[imaginary,0,0,0]],
        [[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
        [[0,0,-imaginary,0],[0,0,0,imaginary],[imaginary,0,0,0],[0,-imaginary,0,0]],
        [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]],
    ]
    collar_angle = 4 * (arb(1) / 480).asin()
    low_angle = 2 * (arb(1) / 1024).atan()
    dimension = PERIOD * SPINS * COLORS
    result = acb_mat(dimension, dimension)

    def index(time, spin, color):
        return (time * SPINS + spin) * COLORS + color

    for time in range(PERIOD):
        angle = low_angle + (collar_angle if time % 2 else 0)
        rotations = [color_rotation(2, pulse * low_angle if time == 2 else 0*low_angle),
                     color_rotation(0, angle), color_rotation(1, angle)]
        for spin in range(SPINS):
            for color in range(COLORS):
                row = index(time, spin, color)
                result[row, row] = 3
                for other_spin in range(SPINS):
                    identity = int(spin == other_spin)
                    for direction, rotation in enumerate(rotations):
                        phase = -1 if direction == 0 else 1
                        for other_color in range(COLORS):
                            column = index(time, other_spin, other_color)
                            entry = (rotation[color, other_color] * (identity - gamma[direction][spin][other_spin])
                                     + rotation[other_color, color] * (identity + gamma[direction][spin][other_spin]))
                            result[row, column] -= phase * entry / 2
                    for step in (-1, 1):
                        neighbor = time + step
                        sign = 1 if 0 <= neighbor < PERIOD else -1
                        column = index(neighbor % PERIOD, other_spin, color)
                        result[row, column] -= arb(sign) * (identity - step * gamma[3][spin][other_spin]) / 2
    return result


def polar_iterate(matrix):
    for _ in range(8):
        matrix = (matrix + matrix.conjugate().transpose().inv()) * (arb(1) / 2)
    return matrix


def main():
    ctx.prec = 192
    upper = polar_iterate(wilson_matrix(1))
    lower = polar_iterate(wilson_matrix(-1))
    # The analytic donor gap and norm on the closed adjoint collar imply
    # 1/sqrt(2) <= sigma(A) <= 13. Both approximation errors in D sum to:
    quotient = (arb(6) / 7) ** (2 ** 8)
    error = 2 * quotient / (1 - quotient)
    assert error < arb(1) / 10**16
    for row in range(SPINS * COLORS):
        for column in range(SPINS * COLORS):
            delta = (upper[row, column] - lower[row, column]) / 2
            if abs(delta) > error + arb(1) / 10**8:
                print("t=0, zero-based spin/color rows", row, column)
                print("difference of the two polar iterates divided by two:", delta)
                print("analytic tail in the difference below 1/10^16; true gap exceeds 1/10^8")
                return
    raise AssertionError("no certified separating entry")


if __name__ == "__main__":
    main()

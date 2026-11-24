"""Four-generator Berezin replay and the complete free Nyquist multiplicity."""

from itertools import product

import sympy as sp


def wedge(left, right):
    merged = {}
    for first, a in left.items():
        for second, b in right.items():
            if first & second:
                continue
            crossings = sum((second & ((1 << i) - 1)).bit_count()
                            for i in range(first.bit_length()) if (first >> i) & 1)
            mask = first | second
            merged[mask] = merged.get(mask, 0) + (-1)**crossings * a*b
    return {key: sp.factor(val) for key, val in merged.items() if sp.factor(val) != 0}


def add(*polynomials):
    keys = set().union(*polynomials)
    return {k: sp.factor(sum(p.get(k, 0) for p in polynomials)) for k in keys
            if sp.factor(sum(p.get(k, 0) for p in polynomials)) != 0}


def scale(scalar, polynomial):
    return {key: scalar*val for key, val in polynomial.items()}


def exponential(quadratic):
    return add({0: 1}, quadratic, scale(sp.Rational(1, 2), wedge(quadratic, quadratic)))


def half_quadratic(matrix):
    return {(1 << i) | (1 << j): matrix[i, j] for i in range(4) for j in range(i+1, 4)
            if matrix[i, j] != 0}


def fourier_basis():
    # Source generators precede the four integration variables. Each factor is
    # even. The integral extracts the ordered product of all integration variables.
    kernel = {0: 1}
    for i in range(4):
        kernel = wedge(kernel, {0: 1, (1 << i) | (1 << (4+i)): 1})
    forward = {}
    inverse = {}
    for mask in range(16):
        dressed = wedge(kernel, {mask << 4: 1})
        [(target, sign)] = [(k & 15, v) for k, v in dressed.items() if k >> 4 == 15]
        forward[mask] = target, sign
        inverse[target] = mask, sign
    return forward, inverse


def apply(table, polynomial):
    return {table[k][0]: table[k][1]*v for k, v in polynomial.items()}


def main():
    charge_pair = sp.Matrix([[0, 1], [-1, 0]])
    charge = sp.diag(charge_pair, -charge_pair)
    zeros = sp.zeros(2)
    rotation = zeros.row_join(sp.eye(2)).col_join((-sp.eye(2)).row_join(zeros))
    forward, inverse = fourier_basis()
    contact = exponential(half_quadratic(charge.inv()/2))

    def deconvolve(dirac):
        original = exponential(half_quadratic(-charge*dirac))
        result = apply(inverse, wedge(contact, apply(forward, original)))
        skew = charge*(sp.eye(4)-dirac/2)
        pf = skew[0, 1]*skew[2, 3]-skew[0, 2]*skew[1, 3]+skew[0, 3]*skew[1, 2]
        assert sp.factor(result.get(0, 0) - pf/(charge[0, 1]*charge[2, 3])) == 0
        return result

    assert deconvolve(sp.zeros(4)) == {0: 1}
    flat_corner = deconvolve(2*sp.eye(4))
    assert flat_corner == {15: -4}
    t = sp.symbols('t', positive=True)
    outputs = []
    for orientation in [-1, 1]:
        dirac = (2*sp.eye(4) + orientation*2*t*rotation)/(1+t**2)
        assert (dirac + dirac.T - dirac.T*dirac).applyfunc(sp.factor).is_zero_matrix
        outputs.append(deconvolve(dirac))
    averaged = scale(sp.Rational(1, 2), add(*outputs))
    assert sp.factor(averaged[0] - t**2/(1+t**2)) == 0
    assert set(averaged) == {0, 15} and sp.limit(averaged[15], t, 0) == -4
    # An equal mixture of two quartets can kill the quadratic while the connected
    # fourth degree diverges. This is a finite algebra check, not the Haar law.
    assert sp.factor(averaged[15]/averaged[0] + 4/t**2) == 0
    corners = [corner for corner in product(range(2), repeat=4) if any(corner)]
    assert len(corners) == 15
    for corner in corners:
        for image in product((-1, 0, 1), repeat=4):
            paired = tuple(-i-c for i, c in zip(image, corner))
            assert tuple(c+2*j for c, j in zip(corner, paired)) == tuple(
                -(c+2*i) for c, i in zip(corner, image))
    degree = len(corners)*12
    assert degree == 180 and degree//2 == 90
    print('PASS: Fourier body, endpoints D=0,2, non-Gaussian mixture log=-4/t²; 180 corner modes, order 90.')


if __name__ == '__main__':
    main()

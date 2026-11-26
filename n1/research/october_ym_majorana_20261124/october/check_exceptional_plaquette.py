"""Exact cutoffs of the bare Wilson transverse vertex on the two exceptional routings."""

from itertools import combinations, permutations

import sympy as sp

z = sp.Symbol("z", nonzero=True)  # exp(i t)


def phase(frequency, axis):
    return z**frequency if axis == 0 else 1


def wilson_cubic(output_axis, input_axis, external, internal):
    """Mixed third derivative using the linear and quadratic plaquette logarithm."""
    axes = (1, output_axis, input_axis)
    momenta = (external, -(internal + external), internal)
    result = 0
    for i, j in combinations(range(4), 2):
        path = []
        edges = [(i, None, 1), (j, i, 1), (i, j, -1), (j, None, -1)]
        for direction, displacement, orientation in edges:
            local = [orientation * phase(freq, displacement) if axis == direction else 0
                     for axis, freq in zip(axes, momenta)]
            quantum = (0, local[1], local[2])
            background = (local[0], 0, 0)
            path.extend((quantum, background) if orientation == 1 else (background, quantum))

        curl = [sum(step[leg] for step in path) for leg in range(3)]
        assert curl[1] == 0 or curl[2] == 0
        for single, left, right in permutations(range(3)):
            # Relative to <X,[B,Y]>, with source labels B=0, X=1, Y=2.
            sign = -sp.LeviCivita(single, left, right)
            bracket = sum(x[left] * y[right] for x, y in combinations(path, 2))
            result += sign * curl[single] * bracket / 2
    return sp.factor(result)


def gauge_fixing(output_axis, input_axis, external, internal):
    # Leading.lean, recordingA, with mark on axis 1 and external momentum on axis 0.
    return (phase(internal, output_axis) * int(output_axis == 1) * (phase(-internal, input_axis) - 1)
            - (phase(internal + external, output_axis) - 1)
            * phase(-(internal + external), input_axis) * int(input_axis == 1))


def multiply(left, right):
    """Product with every parameter squared set to zero."""
    result = {}
    for i, a in left.items():
        for j, b in right.items():
            if not (i & j):
                result[i | j] = result.get(i | j, sp.zeros(2)) + a * b
    return result


def exponential(terms):
    result = {0: sp.eye(2)}
    for order in range(1, len(terms) + 1):
        for selected in permutations(terms, order):
            mask, matrix = 0, sp.eye(2)
            for index, generator in selected:
                mask |= 1 << index
                matrix *= generator
            result[mask] = result.get(mask, sp.zeros(2)) + matrix / sp.factorial(order)
    return result


def matrix_action(legs):
    """Complexified mixed derivative of the October SU(2) price 1-Re(tr U)/2."""
    coefficient = 0
    for i, j in combinations(range(4), 2):
        value = {0: sp.eye(2)}
        for axis, shift, orientation in [(i, None, 1), (j, i, 1), (i, j, -1), (j, None, -1)]:
            blocks = [[], []]
            for index, (kind, direction, frequency, generator) in enumerate(legs):
                if axis == direction:
                    blocks[kind].append((index, orientation * phase(frequency, shift) * generator))
            for block in (blocks if orientation == 1 else reversed(blocks)):
                value = multiply(value, exponential(block))
        coefficient -= value.get((1 << len(legs)) - 1, sp.zeros(2)).trace() / 2
    return sp.factor(coefficient)


if __name__ == "__main__":
    generators = [-sp.I * sp.Matrix([[0, 1], [1, 0]]),
                  -sp.I * sp.Matrix([[0, -sp.I], [sp.I, 0]]),
                  -sp.I * sp.diag(1, -1)]
    x, y, b = generators
    # The source inner product is -Re(tr(X Y))/2 on anti-Hermitian matrices.
    for i, generator in enumerate(generators):
        for j, other in enumerate(generators):
            assert -(generator * other).trace()/2 == int(i == j)
    color_contraction = -(x * (b*y-y*b)).trace()/2
    assert color_contraction == -2
    vertices = {}
    for external, internal in [(1, 0), (-1, 1), (1, -1), (-1, 0)]:
        vertex = sp.zeros(4)
        for i in range(4):
            for j in range(4):
                universal = wilson_cubic(i, j, external, internal)
                direct = matrix_action([(1, 1, external, b), (0, i, -(internal+external), x),
                                        (0, j, internal, y)])
                assert sp.cancel(direct - color_contraction * universal) == 0
                vertex[i, j] = sp.factor(universal + gauge_fixing(i, j, external, internal))
        vertices[external, internal] = vertex

    d = 2-z-1/z
    for left, right in [((-1, 1), (1, 0)), ((-1, 0), (1, -1))]:
        trace = (vertices[left] * vertices[right]).trace()
        assert sp.cancel(trace + d*(8-3*d/4)) == 0
    casimir = sum((b*(u*(u*b-b*u)-(u*b-b*u)*u)).trace()/2 for u in generators)
    assert casimir == 8
    for direction in range(4):
        for u in generators:
            direct = matrix_action([(1, 1, 1, b), (1, 1, -1, b),
                                    (0, direction, 0, u), (0, direction, 0, u)])
            norm_bracket = -((u*b-b*u)**2).trace()/2
            expected = 0 if direction == 1 else (
                phase(1, direction)+phase(-1, direction))*norm_bracket
            assert sp.cancel(direct-expected) == 0
    print("October SU(2) basis Gram matrix is the identity; color contraction is -2 and C_A=8.")
    print("64 routed Wilson cubic entries checked by direct SU(2) matrices.")
    print("Both factored axis traces equal -stone(t)*(8-3*stone(t)/4).")
    print("12 Wilson quartic entries checked; the color/axis trace is C_A*(2*cos(t)+4).")

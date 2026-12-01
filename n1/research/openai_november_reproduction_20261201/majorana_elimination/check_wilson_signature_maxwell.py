"""Check the exact form projection, adjoint tangent and separated Wick coefficient."""
from itertools import combinations, product

import sympy as sp


def divergence_projection():
    faces = tuple(combinations(range(4), 2))
    total = sp.zeros(6)
    count = 0
    for phases in product((sp.S.One, -sp.S.One, sp.I, -sp.I), repeat=4):
        diff = [z-1 for z in phases]
        norm = sum((x*x.conjugate()).expand() for x in diff)
        if norm == 0:
            continue
        curl = sp.zeros(6, 4)
        for row, (i, j) in enumerate(faces):
            curl[row, i], curl[row, j] = -diff[j], diff[i]
        projection = (curl*curl.H/norm).applyfunc(sp.expand)
        assert projection.H == projection
        assert (projection*curl-curl).applyfunc(sp.expand).is_zero_matrix
        assert projection.trace() == 3 and (curl*sp.Matrix(diff)).applyfunc(sp.expand).is_zero_matrix
        total += projection
        count += 1
    assert all(sp.expand(total[j, j]) == sp.Rational(count, 2) for j in range(6))
    return count


def calibrated_coefficient():
    sx = sp.Matrix([[0, 1], [1, 0]])
    sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sz = sp.diag(1, -1)
    for x, y, z in ((sx, sy, sz), (sy, sz, sx), (sz, sx, sy)):
        assert x*y-y*x == 2*sp.I*z

    position = sp.symbols("t x y z", real=True)
    radius = sp.Symbol("r", positive=True)
    axis = dict(zip(position, (radius, 0, 0, 0)))
    green = 1/(4*sp.pi**2*sum(v**2 for v in position))
    hessian = sp.hessian(green, position).subs(axis)

    def between(first, second):
        i, j = first
        k, l = second
        return (-int(j == l)*hessian[i, k] + int(j == k)*hessian[i, l]
                + int(i == l)*hessian[j, k] - int(i == k)*hessian[j, l])

    electric = [(0, 1), (0, 2), (0, 3)]
    magnetic = [(2, 3), (3, 1), (1, 2)]
    wick = 0
    for (i, e), (j, b) in product(enumerate(electric), enumerate(magnetic)):
        assert sp.simplify(between(e, electric[j])*sp.pi**2*radius**4) == -int(i == j)
        assert sp.simplify(between(magnetic[i], b)*sp.pi**2*radius**4) == int(i == j)
        assert between(e, b) == 0
        wick += between(e, electric[j])*between(magnetic[i], b) + between(e, b)*between(magnetic[i], electric[j])
    coefficient = sp.simplify(3*(4/sp.pi**2)**2*radius**8*wick)
    assert coefficient == -144/sp.pi**8
    return coefficient


if __name__ == "__main__":
    print(f"{divergence_projection()} exact nonzero four-torus curl projections")
    print(f"fundamental-to-adjoint commutators and separated Wick coefficient {calibrated_coefficient()}")

"""Exact ordered-plane and Clifford checks for the centered clover kernel."""

from itertools import combinations

import sympy as sp


PLANES = list(combinations(range(4), 2))


def plane_matrix(hessian):
    def entry(row, col):
        i, j = PLANES[row]
        k, ell = PLANES[col]
        return (int(j == ell) * hessian[i, k] - int(j == k) * hessian[i, ell]
                - int(i == ell) * hessian[j, k] + int(i == k) * hessian[j, ell])
    return sp.Matrix(6, 6, entry)


def check():
    x = sp.Matrix([[0, 1], [1, 0]])
    y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    z = sp.diag(1, -1)
    gammas = [sp.kronecker_product(z, sp.eye(2))]
    gammas += [sp.kronecker_product(x, m) for m in (x, y, z)]
    spin_planes = [gammas[i] * gammas[j] for i, j in PLANES]
    for v in (sp.Matrix([1, 0, 0, 0]), sp.Matrix([1, 2, 2, 4]) / 5):
        assert v.dot(v) == 1
        projector = plane_matrix(v * v.T)
        assert projector**2 == projector and projector.trace() == 3
        slash = sum((g * a for g, a in zip(gammas, v)), sp.zeros(4))
        hessian = sp.eye(4) - 4 * v * v.T
        covariance = plane_matrix(hessian)
        total = sum((covariance[i, j] * left * slash * (-right)
                     for i, left in enumerate(spin_planes)
                     for j, right in enumerate(spin_planes)), sp.zeros(4))
        assert (total - 12 * slash).applyfunc(sp.expand) == sp.zeros(4)
        for axis in range(4):
            reflection = sp.eye(4)
            reflection[axis, axis] = -1
            face_signs = sp.diag(*[reflection[i, i] * reflection[j, j] for i, j in PLANES])
            reflected = reflection * v
            assert plane_matrix(reflected * reflected.T) == face_signs * projector * face_signs
    print("curl rank 3, four Brillouin face signs, spin contraction 12 gamma(u): exact")


if __name__ == "__main__":
    check()

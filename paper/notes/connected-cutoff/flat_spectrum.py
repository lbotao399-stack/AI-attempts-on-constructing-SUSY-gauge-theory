"""Finite arithmetic check of the two H² spectra in FlatHolonomy.md (SymPy)."""
from functools import lru_cache
from itertools import product
from sympy import I, Matrix, Rational, SparseMatrix, eye, kronecker_product, trace

pauli = (Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), Matrix.diag(1, -1))
gamma = (
    Matrix([[0,0,0,-I], [0,0,-I,0], [0,I,0,0], [I,0,0,0]]),
    Matrix([[0,0,0,-1], [0,0,1,0], [0,1,0,0], [-1,0,0,0]]),
    Matrix([[0,0,-I,0], [0,0,0,I], [I,0,0,0], [0,-I,0,0]]),
    Matrix([[0,0,1,0], [0,0,0,1], [1,0,0,0], [0,1,0,0]]),
)
gamma5 = Matrix.diag(1,1,-1,-1)


def step(x, i, period):
    return tuple((z + (j == i)) % period for j, z in enumerate(x))


def verify(twist):
    def link(y, j):
        return twist if y[0] == 3 and j == 0 else eye(2)
    assert twist.H * twist == eye(2) and twist.det() == 1
    for y in product(range(4), repeat=4):
        for i, j in product(range(4), repeat=2):
            assert (link(y,i) * link(step(y,i,4),j) ==
                    link(y,j) * link(step(y,j,4),i))

    @lru_cache(None)
    def hop(x, j):
        y = tuple(2 * r + 1 for r in x)
        g = link(y, j) * link(step(y,j,4), j)
        return Matrix(3, 3, lambda a, b:
            (-1)**x[j] * trace(pauli[a] * g * pauli[b] * g.H) / 2)

    sites = list(product(range(2), repeat=4))
    h = SparseMatrix(192,192,{})
    for r,x in enumerate(sites):
        h[12*r:12*r+12,12*r:12*r+12] = kronecker_product(3*gamma5, eye(3))
        for j in range(4):
            y = step(x,j,2)
            q = sites.index(y)
            t, s = hop(x,j), hop(y,j).H
            h[12*r:12*r+12,12*q:12*q+12] = Rational(1,2)*(
                kronecker_product(gamma5*gamma[j],t-s)-kronecker_product(gamma5,t+s))
    assert h.H == h
    a, unit = h*h, SparseMatrix.eye(192)
    assert (a-7*unit)*(a-13*unit)*(a-19*unit) == SparseMatrix.zeros(192,192)
    return tuple(trace((a-b*unit)*(a-c*unit)) / ((k-b)*(k-c))
                 for k,b,c in [(7,13,19), (13,7,19), (19,7,13)])


if __name__ == "__main__":
    for g, expected in [(eye(2), (0,192,0)), (I*pauli[2], (64,64,64))]:
        actual = verify(g)
        assert actual == expected
        print("Multiplicities for H² = 7, 13, 19:", actual)

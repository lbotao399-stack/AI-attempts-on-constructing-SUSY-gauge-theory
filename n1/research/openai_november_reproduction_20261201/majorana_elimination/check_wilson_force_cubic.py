"""Exact site Fierz identity, derivative jets and separated cubic Wick coefficient."""
from itertools import permutations, product
import sympy as sp


def matrices():
    i, eye, zero = sp.I, sp.eye(2), sp.zeros(2)
    pauli = (sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,-i],[i,0]]), sp.diag(1,-1))
    gamma = [zero.row_join(eye).col_join(eye.row_join(zero))]
    gamma.extend(zero.row_join(-i*s).col_join((i*s).row_join(zero)) for s in pauli)
    # Original Weyl basis, C = gamma_2 gamma_0.
    return gamma, gamma[2]*gamma[0]


def signed_terms(matrix):
    for (i,j), value in matrix.todok().items():
        yield i,j,value


def ordered_vertex(gamma, bilinear):
    # Ordering the three fields by color cancels the Levi-Civita permutation.
    vertex = [sp.MutableSparseMatrix(4, 64, {}) for _ in range(3)]
    for a,b,c in permutations(range(3)):
        for (alpha,l,pin), (i,j,coefficient) in product(
                signed_terms(gamma), signed_terms(bilinear)):
            indices = [0,0,0]
            indices[a], indices[b], indices[c] = l,i,j
            column = 16*indices[0]+4*indices[1]+indices[2]
            vertex[c][alpha,column] += pin*coefficient
    return [sp.SparseMatrix(v) for v in vertex]


def main():
    gamma, charge = matrices()
    eye = sp.eye(4)
    reflection = -charge*gamma[0]
    for nu, g in enumerate(gamma):
        sign = -1 if nu == 0 else 1
        assert g.conjugate()*reflection == sign*reflection*g
    assert reflection.T*charge.conjugate()*reflection == -charge

    vector = [ordered_vertex(g, charge*g) for g in gamma]
    zero = sp.zeros(4,64)
    assert sum((v for row in vector for v in row), zero) == zero
    scalar = [ordered_vertex(g, charge) for g in gamma]
    regular = gamma[0]
    first = [g-4*int(i == 0)*gamma[0] for i,g in enumerate(gamma)]

    def second(i,j):
        return (-4*(int(j == 0)*gamma[i]+int(i == 0)*gamma[j]+int(i == j)*gamma[0])
                +24*int(i == j == 0)*gamma[0])

    table = sp.zeros(4)
    for mu,nu in product(range(4), repeat=2):
        total = sp.zeros(4)
        for left,right in product(range(3), repeat=2):
            kernels = [regular]*3
            if left == right:
                kernels[left] = second(mu,nu)
            else:
                kernels[left], kernels[right] = first[mu], first[nu]
            compressed = sp.kronecker_product(
                *(sp.SparseMatrix(g*charge.inv()) for g in kernels))
            # The negative Wick sign for three ordered colors cancels the
            # sign from differentiating the right endpoint of the propagator.
            total += scalar[mu][left]*compressed*scalar[nu][right].T*charge
        table[mu,nu] = (gamma[0]*total).trace()/4
        assert total == table[mu,nu]*gamma[0]
    assert table == sp.Matrix([[90,6,6,6],[6,162,-18,-18],
                               [6,-18,162,-18],[6,-18,-18,162]])
    assert sum(table)/8 == 63
    # Local EOM and total-derivative test at complex null momenta.
    spin = [sp.Matrix([1,0]), sp.Matrix([0,1]), sp.Matrix([-1,-1])]
    momenta = [sp.Matrix([[s[1],-s[0]],[0,0]]) for s in spin]
    assert all(p.det() == 0 and p*s == sp.zeros(2,1) for p,s in zip(momenta,spin))
    assert sum(momenta,sp.zeros(2)) == sp.zeros(2)
    witness = sum(((spin[b].T * charge[:2,:2] * spin[c])[0]*momenta[c]*spin[a]
                   for a,b,c in permutations(range(3))), sp.zeros(2,1))
    assert witness == sp.Matrix([6,0])
    print("All 16 spin-direction contractions, summed site Fierz identity,")
    print("reflection signs, and the three null-mode test passed. Coefficient 504/8 = 63.")


if __name__ == "__main__":
    main()

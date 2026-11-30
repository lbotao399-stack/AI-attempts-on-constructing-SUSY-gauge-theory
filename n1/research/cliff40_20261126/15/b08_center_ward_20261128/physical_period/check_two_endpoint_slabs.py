"""Replay the four face cuts on a charged Wilson block with the thermal seam."""
from itertools import product

from sympy import Matrix, Rational, diag, eye, zeros


def verify():
    # A time slice carries the two spin components of a charged spatial mode.
    # gamma_0=sigma_3, gamma_1=sigma_2; each cos/sin is a Cartan link phase.
    phases = [(1, 0), (0, 1), (-1, 0), (0, -1), (0, 1),
              (1, 0), (0, -1), (1, 0), (-1, 0), (0, 1)]
    n = len(phases)
    mass = Rational(1, 2592)
    spin = Matrix([[0, 1], [-1, 0]])
    kinetic = diag(*[(2 + mass - cosine)*eye(2) + sine*spin for cosine, sine in phases])
    # The two core intervals are {0,1} and {4,5}.
    faces_a, faces_b, exterior_hops = (zeros(2*n) for _ in range(3))
    for time in range(n):
        neighbor = (time + 1) % n
        target = faces_a if time in (1, 9) else faces_b if time in (3, 5) else exterior_hops
        hop = 1 if neighbor == 0 else -1
        target[2*neighbor, 2*time] = hop
        target[2*time+1, 2*neighbor+1] = hop

    base = kinetic + exterior_hops
    matrices = {(i, j): base + i*faces_a + j*faces_b for i, j in product(range(2), repeat=2)}
    g0, gb, ga, full = (matrices[key].inv() for key in [(0, 0), (0, 1), (1, 0), (1, 1)])
    indices_a = list(range(4))
    indices_b = list(range(8, 12))
    short, long = list(range(4, 8)), list(range(12, 20))
    left = (gb*faces_b)[indices_b, :]
    right = (faces_a*ga)[:, indices_a]
    terms = []
    for interval, spin_component in [(short, 0), (long, 1)]:
        left_block = left[:, interval]
        right_block = right[interval, :]
        assert left_block[:, 1-spin_component::2].is_zero_matrix
        assert right_block[1-spin_component::2, :].is_zero_matrix
        term = left_block*g0[interval, interval]*right_block
        assert not term.is_zero_matrix
        terms.append(term)
    remainder = (gb*faces_a*full*faces_b*ga)[indices_b, indices_a]
    assert not remainder.is_zero_matrix
    assert full[indices_b, indices_a] == terms[0] + terms[1] + remainder
    assert (eye(2*n)-gb*faces_b)*g0*(eye(2*n)-faces_a*ga) + gb*faces_a*full*faces_b*ga == full

    def determinant(sites):
        return matrices[1, 1][sites, sites].det(method="domain-ge")

    ext = short + long
    factorized = determinant(indices_a + ext)*determinant(indices_b + ext)/determinant(ext)
    det = {key: value.det(method="domain-ge") for key, value in matrices.items()}
    assert factorized == det[1, 0]*det[0, 1]/det[0, 0]
    assert 0 < factorized != det[1, 1]
    assert faces_a.rank() == faces_b.rank() == 4
    print("Four face cuts, both nonzero spin-projected arcs, nonzero remainder, and exterior determinant passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    verify()

"""Exact finite checks for the thermal winding, helical splitting and period-three links."""
from itertools import combinations, permutations, product
from pathlib import Path
import runpy

import sympy as sp


def spin_and_winding():
    packet = Path(__file__).resolve().parent
    gamma, _, _ = runpy.run_path(str(packet / "verify_overlap.py"))["spin_matrices"]()
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    generators = [sp.I * matrix for matrix in pauli]
    assert [matrix[2:, :2] for matrix in gamma] == generators + [sp.eye(2)]
    trace = 0
    for order in permutations(range(3)):
        sign = (-1)**sum(i > j for i, j in combinations(order, 2))
        trace += sign * sp.prod(generators[k] for k in order).trace()
    assert abs(trace) == 12
    assert 2 * abs(trace) * (2 * sp.pi**2) / (24 * sp.pi**2) == 2

    # Exact helical two-state blocks, with momentum and energy in torus units.
    alpha, epsilon = sp.symbols("alpha epsilon", real=True)
    wave = 2 * sp.pi
    central_roots = (sp.pi - sp.sqrt(sp.pi**2 - epsilon**2),
                     -sp.pi + sp.sqrt(sp.pi**2 - epsilon**2))
    for k, root in zip((-wave, 0), central_roots):
        block = sp.Matrix([[k+alpha, epsilon], [epsilon, -(k+wave+alpha)]])
        assert sp.simplify(block.det().subs(alpha, root)) == 0
    assert (sp.diag(-wave, -wave)).inv() == -sp.eye(2) / wave


def microscopic_links():
    pattern = (1, 0, -1)
    differences = [pattern[(s+1) % 3] - pattern[s] for s in range(3)]
    assert differences == [-1, -1, 2]
    for site in product(range(3), repeat=4):
        s = sum(site) % 3
        for mu in range(4):
            assert mu * pattern[(-s-1) % 3] == -mu * pattern[s]
            assert sum(mu * pattern[(s+j) % 3] for j in range(3)) == 0
        for mu, nu in combinations(range(4), 2):
            angle = (mu-nu)*pattern[s] + (nu-mu)*pattern[(s+1) % 3]
            assert angle == (nu-mu)*differences[s]
            assert angle != 0
    coefficient = sum((mu-nu)**2 * d**2 for mu, nu in combinations(range(4), 2)
                      for d in differences) / sp.Integer(6)
    assert coefficient == 20
    assert coefficient * sp.Rational(9, 40) == sp.Rational(9, 2)


def noncommuting_temporal_faces():
    # In temporal gauge, face = next transverse link times the inverse
    # of the preceding link. Check reconstruction including order.
    i = sp.I
    z_link = sp.diag((3+4*i)/5, (3-4*i)/5)
    x_link = sp.Matrix([[3, 4*i], [4*i, 3]]) / 5
    directions = [z_link, x_link, z_link.H]
    start = x_link.H
    previous = start
    sequence = [start]
    for step in range(11):
        previous = (directions[step % 3] * previous).applyfunc(sp.expand_complex)
        sequence.append(previous)
    faces = [(later * earlier.H).applyfunc(sp.simplify)
             for earlier, later in zip(sequence, sequence[1:])]
    assert all(face == directions[j % 3] for j, face in enumerate(faces))
    assert x_link * z_link != z_link * x_link
    for side in (96, 288):
        volume = side**4
        assert 3*(volume-side**3)-9*side**3 == 3*volume-12*side**3
        assert 3*(4*volume-(volume-1)) == 9*volume+3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    spin_and_winding()
    microscopic_links()
    noncommuting_temporal_faces()
    print("Temporal face reconstruction and tree dimension counts passed.")
    print("Two charged windings, two helical roots, 486 rough faces and energy coefficient 20 passed.")

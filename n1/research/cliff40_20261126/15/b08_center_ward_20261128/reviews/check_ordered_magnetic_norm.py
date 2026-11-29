"""Exact quaternion and Gaussian ordered-contact checks on the entire four-mode Fock space."""

from itertools import combinations, product
from pathlib import Path
import importlib.util
import sympy as s

original = Path(__file__).resolve().parents[2] / "b08_complete_current_energy_20261128/integrated/verify_complete_current_short_time_bound.py"
spec = importlib.util.spec_from_file_location("original_short_time", original)
source = importlib.util.module_from_spec(spec)
spec.loader.exec_module(source)
pauli, gamma = source.gamma_frame()
epsilon = s.I * pauli[1]
blocks = []
for i, k in combinations(range(3), 2):
    block = pauli[i] * pauli[k]
    assert gamma[1 + i] * gamma[1 + k] == s.diag(block, block)
    assert block * epsilon == epsilon * block.conjugate()
    blocks.append(block)

curvatures = s.Matrix([[1, -2, 3], [2, 1, -1]])
site_matrices = [sum((curvatures[x, p] * blocks[p] for p in range(3)), s.zeros(2)) for x in range(2)]
h = site_matrices[0].row_join(site_matrices[1])
spatial = s.Matrix([[3, -1], [-1, 4]])
wilson = s.kronecker_product(spatial, s.eye(2))
inverse = wilson.inv()
scalar = sum((curvatures[:, p].T * spatial.inv() * curvatures[:, p])[0] for p in range(3))
assert (h * inverse * h.H - scalar * s.eye(2)).applyfunc(s.expand) == s.zeros(2)

c = [source.car_annihilation(mode, 4) for mode in range(4)]
pairing = sum(((s.I + i - 2*j)*c[i]*c[j]/8 for i, j in combinations(range(4), 2)), s.zeros(16))
exponential = s.eye(16) + pairing + pairing**2/2
assert pairing**3 == s.zeros(16)
middle = s.zeros(16)
for i, j in product(range(16), repeat=2):
    left = [k for k in range(4) if i & (1 << k)]
    right = [k for k in range(4) if j & (1 << k)]
    if len(left) == len(right):
        middle[i, j] = wilson.det() * inverse.extract(left, right).det()
density = exponential * middle * exponential.H
density_inverse = density.inv()
rows = [sum((h[r, i] * c[i] for i in range(4)), s.zeros(16)) for r in range(2)]

for r, j in product(range(2), repeat=2):
    # Congruence by F^(1/2) removes both outside square roots from the CAR test.
    lhs = rows[r] * density * rows[j].H + density * rows[j].H * density_inverse * rows[r] * density
    assert (lhs - (scalar * density if r == j else s.zeros(16))).applyfunc(s.expand) == s.zeros(16)
print("All spin blocks, both complete canonical rows, and four full Fock contacts passed.")

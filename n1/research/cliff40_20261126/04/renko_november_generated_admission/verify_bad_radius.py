from fractions import Fraction as F
from itertools import product

checks = 0


def check(condition):
    global checks
    assert condition
    checks += 1


offsets = list(product((-1, 0, 1), repeat=4))
check(len(offsets) == 81)
check(max(sum(abs(a) for a in z) for z in offsets) == 4)
check(F(81, 9 * 9) == 1)

# Positive root-to-root paths are disjoint, including the periodic seam.
edges = set()
for root in product(range(2), repeat=4):
    for axis in range(4):
        for step in range(3):
            anchor = [3 * c for c in root]
            anchor[axis] = (anchor[axis] + step) % 6
            edge = tuple(anchor), axis
            check(edge not in edges)
            edges.add(edge)
check(len(edges) == 16 * 4 * 3)

check(9 * 9 * 4 == 324)
check(9 * 9 * 3 == 243)
check(5 * 8 == 40)
check(8 * 5 * 324 + 5 * 243 == 14175)
check(2 * 14175 == 28350)
check(40 <= 28350)
check(54 * 28350 * 2 == 3061800)
check(216 * F(1, 432) == F(1, 2))
check(F(3061800, 3) == 1020600)
check(F(56700, 3) == 18900)

for radius in range(1, 17):
    endpoint_capacity = (2 * radius + 1) ** 4
    edge_capacity = 2 * endpoint_capacity
    kappa = 1020600 * (1 + 2 * endpoint_capacity) + 18900 * radius * edge_capacity
    mass = F(1, 2 * (54 + 6 * kappa))
    check(mass <= F(1, 2592))
    check(F(1, kappa) * (1 - 54 * mass) - 6 * mass == F(1, 2 * kappa))
    check(F(1, kappa) <= F(1, 2 * (1 + 2 * endpoint_capacity)))

# Exact scalar slack for the independent physical posterior transfer.
flat_gap = F(1, 648)
mass = F(1, 15552)
fundamental_defect = F(1, 576)
pin_difference = 8 * fundamental_defect
check(pin_difference == F(1, 72))
check(flat_gap / 2 - 3 * mass - pin_difference**2 == F(1, 2592))
check(1 - 54 * F(1, 2592) > 0)

# Negative control: omitting the adjoint factor 2 falsely accepts this radius.
too_large_defect = F(1, 288)
check(flat_gap / 2 - 3 * mass - (8 * too_large_defect)**2 < F(1, 2592))
check(flat_gap / 2 - 3 * mass - (4 * too_large_defect)**2 == F(1, 2592))

print(f"PASS: {checks} exact finite controls.")
print("Scope: normalization, root-path counting, energy/mass constants, pin factor-2 regression.")
print("Not a Haar-posterior simulation, not a proof of conditional hypothesis (P), not Lean formalization.")

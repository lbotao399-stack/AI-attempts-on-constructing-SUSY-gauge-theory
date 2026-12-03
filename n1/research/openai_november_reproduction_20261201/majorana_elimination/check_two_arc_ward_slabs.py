"""Exact two-pin Pfaffian and Schur deletion checks on antiperiodic rings."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

import sympy as sp


pfaffian = run_path(str(Path(__file__).with_name(
    "check_sparse_wilson_majorana_endpoint.py")))["pfaffian"]


def subsets(items):
    return [frozenset(s) for size in range(len(items) + 1)
            for s in combinations(items, size)]


def ring(first_diagonal):
    # Two Grassmann coordinates at each slice. Both oriented hops cross the seam.
    operator = sp.diag(first_diagonal, 2, 0, 3, 0, 5, 0, 7)
    for i in range(8):
        j = (i + 1) % 8
        seam = -1 if j == 0 else 1
        operator[i, j] = seam * (i + 2)
        operator[j, i] = seam * (3 - 2*i)
    return operator


def check_ring(operator):
    matrix = sp.zeros(16)
    for i in range(8):
        for j in range(8):
            matrix[2*i, 2*j+1] = operator[i, j]
            matrix[2*j+1, 2*i] = -operator[i, j]
    left_arc, right_arc = (1, 3), (5, 7)
    updates = {}
    for h in left_arc + right_arc:
        slab = [2*h, 2*h+1]
        left = [2*(h-1), 2*(h-1)+1]
        right = [2*((h+1) % 8), 2*((h+1) % 8)+1]
        cross = matrix[left, slab] * matrix[slab, slab].inv() * matrix[slab, right]
        update = sp.zeros(16)
        for i, row in enumerate(left):
            for j, col in enumerate(right):
                update[row, col] = cross[i, j]
                update[col, row] = -cross[i, j]
        updates[h] = update
    # Native ordering of pins on opposite arcs, including a full zero Pfaffian.
    keep = [i for i in range(16) if i not in (0, 9)]
    values = {}
    for cut in subsets(left_arc + right_arc):
        changed = matrix + sum((updates[h] for h in cut), sp.zeros(16))
        values[cut] = pfaffian(changed[keep, keep])
        if cut.intersection(left_arc) and cut.intersection(right_arc):
            assert values[cut] == 0
    def difference(arcs):
        return sum((-1)**len(cut) * values[cut] for cut in subsets(arcs))
    original = values[frozenset()]
    assert original != 0
    assert original == difference(left_arc) + difference(right_arc) - difference(left_arc + right_arc)
    return original


def check_electric_projection():
    """The mixing sink is electric. Each extra electric leaf has two temporal links."""
    for pattern in range(1,16):
        temporal_edges = sum(3 << (2*i) for i in range(4) if pattern & (1 << i))
        character = [(-1)**((signs & temporal_edges).bit_count()) for signs in range(256)]
        values = character.copy()
        # Use 4(L-j I) so every coefficient in the flip replay is an integer.
        for shift in (1,2,3):
            values = [(8-4*shift)*value - sum(values[signs ^ (1 << e)] for e in range(8))
                      for signs,value in enumerate(values)]
        expected = 6*4**3 if pattern==15 else 0
        assert all(v==expected*f for v,f in zip(values,character,strict=True))
    plus,minus,dplus,dminus = sp.symbols('plus minus dplus dminus')
    mass = sp.Matrix([plus-minus,plus+minus])
    mixing = sp.Matrix([dplus+dminus,dplus-dminus])
    assert (sp.det(mass.row_join(mixing))+2*(plus*dminus+minus*dplus)).expand()==0


if __name__ == "__main__":
    check_electric_projection()
    print("15 leaf patterns on 256 center assignments and the projected spin determinant checked.")
    zero, one = ring(0).det(), ring(1).det()
    assert one != zero
    singular = ring(-zero/(one-zero))
    assert singular.rank() == 7
    for operator in (singular, ring(1), ring(-2)):
        print("det(D), ordered complementary Pfaffian:", operator.det(), check_ring(operator))
    print("48 exact cut evaluations; both arc products and rank-deficient full matrix checked.")

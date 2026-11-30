"""Check the actual Wilson spin blades and the private links on their clover leaves."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

import sympy as sp

directory = Path(__file__).resolve().parent
sys.path.insert(0, str(directory.parent / "ward_ensemble"))
sys.path.insert(0, str(directory))
from check_six_clover_sheet import clover_leaves
from ward_sample import BIVECTOR, G5, GAMMA, PLANES


def exact_spin(block):
    def exact(value):
        real, imag = value.real, value.imag
        assert real == int(real) and imag == int(imag)
        return int(real) + sp.I*int(imag)
    return sp.Matrix([[exact(value) for value in row] for row in block])


def check_spin():
    blades = {plane: exact_spin(block) for plane, block in zip(PLANES, BIVECTOR, strict=True)}
    factor = exact_spin(G5)
    electric = [blades[0, i] for i in (1, 2, 3)]
    magnetic = [blades[2, 3], -blades[1, 3], blades[1, 2]]
    for group in (electric, magnetic):
        for i, left in enumerate(group):
            assert left.H == -left
            for j, right in enumerate(group):
                assert left*right.H + right*left.H == 2*int(i == j)*sp.eye(4)
    for i, left in enumerate(electric):
        for j, right in enumerate(magnetic):
            assert left*right.H + right*left.H == -2*int(i == j)*factor
            for sign in (-1, 1):
                temporal = (sp.eye(4) + sign*exact_spin(GAMMA[0]))/2
                assert temporal*left*right.H*temporal == sp.zeros(4)
    assert factor == factor.H and factor**2 == sp.eye(4) and factor.trace() == 0
    print("Exact Clifford bilinears passed for all six original blades and both temporal spins")


def check_links():
    tested = 0
    for side in (3, 4, 6, 9):
        for root in ((0, 0, 0, 0), (side-1,)*4):
            leaves = [leaf for plane in combinations(range(4), 2)
                      for leaf in clover_leaves(root, plane, side)]
            counts = Counter((site, axis) for leaf in leaves for site, axis, _ in leaf)
            for leaf in leaves:
                assert sum(counts[site, axis] == 1 for site, axis, _ in leaf) == 2
                tested += 1
    print(f"Two private bonds on each of {tested} actual rooted leaves")


if __name__ == "__main__":
    check_spin()
    check_links()

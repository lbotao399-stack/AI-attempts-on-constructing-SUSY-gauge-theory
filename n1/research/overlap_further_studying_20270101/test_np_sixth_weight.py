"""Exact rank and cut checks for sixth-weight.md."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_np_translation_square import combine


def coefficients():
    for b, c, xi in product(range(-3, 4), range(-3, 4), (Q(5, 3), -2, 9)):
        if not b and c:
            assert all(B*c != D*b for B in (-1, 1, 2) for D in range(-3, 4))
            continue
        B, D = (b, c) if b else (1, 0)
        assert B and B*c == D*b
        left = {"(SS)F": 1, "F": -xi}
        first = {"(SS)F": 1, "S(SF)": -1}
        middle = {"S(SF)": B, "S(XC)": -D}
        right = {"(SX)C": 1}
        second = {"(SX)C": 1, "S(XC)": -1}
        assert combine((B, left), (-B, first), (-1, middle),
                       (-D, right), (D, second)) == {"F": -B*xi}
        if b:
            assert combine((-xi, {"XC": 1}), (xi, {"XC": 1, "W": -b})) == {
                "W": -xi*b}


def cuts():
    # Use twice the weight and twice the dimension.
    for n in range(1, 513):
        z = n+2
        a = z-4
        assert z+2 == 6+a
        assert z+2-n == 4 and z+2-4-n == 0 and z+2-4 > 0
        for target, ghost in ((z, 5), (z+2, 7)):
            src = target+4
            assert src-(n+1) == ghost
            assert (3*src-(n+1))+1 == (3*target-n)+12
            if n == 12:
                assert (src, 3*src-(n+1)) in ((18, 41), (20, 47))


def derivative_rank():
    # Highest homogeneous term in the scalar direction equation.
    # For either nonzero constant component one maximal minor is triangular.
    for i in range(40):
        for a, b in ((-2, 0), (0, 7), (3, -5), (-1, 4)):
            first = int(a != 0)
            for j in range(i+1):
                row = {j: (i+1-j)*b, j+1: (j+1)*a}
                assert row[j+first]
                if first:
                    assert max(row) == j+first
                else:
                    assert min(row) == j+first


def ranks():
    # All pairs of 2x2 maps over F2, including intersections of nontrivial
    # images with neither image contained in the other.
    for a, b, c, d in product(range(4), repeat=4):
        S = [0, a, b, a ^ b]
        X = [0, c, d, c ^ d]
        subspace = [v for v in S if v in X]
        assert len(subspace) == S.count(0)*len(set(S).intersection(X))
        assert len(set(subspace)) == len(set(S).intersection(X))


if __name__ == "__main__":
    coefficients()
    cuts()
    derivative_rank()
    ranks()
    print("Sixth weight: signs, 512 grades, scalar jet minors and 256 subspaces passed")

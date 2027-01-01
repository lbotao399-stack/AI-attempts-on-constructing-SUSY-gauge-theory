"""Spin and translation checks for spinor-quotient.md. No perturbative maps."""
from itertools import permutations, product
from math import prod
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_np_three_spinors import mult, square, pair, weights, jet
from test_np_hypercubic import sign, chars


def spin_chars(rotation):
    # Tensoring spin j by spin one gives j+1, j, j-1.
    a, b = rotation
    return (1, a, b, a*b-b-a)


def finite_group():
    values = {}
    for p, s in product(permutations(range(4)), product((1, -1), repeat=4)):
        if sign(p)*prod(s) != 1:
            continue
        plus = spin_chars(chars(p, s, 1))
        minus = spin_chars(chars(p, s, -1))
        for i, j in product(range(4), range(3)):
            if i+j <= 4:
                values[i, j] = values.get((i, j), 0)+plus[i]*minus[j]
    assert {k: v for k, v in values.items() if v} == {(0, 0): 192, (2, 2): 192}


def mults(rep):
    return (mult(rep, 1, 0), mult(rep, 3, 4))


def counts():
    light = pair(jet("p"), jet("A")+jet("B"))
    middle = pair(jet("p", 1), jet("A")+jet("B"))
    middle += pair(jet("p"), jet("A", 1)+jet("B", 1))
    middle += pair(square(jet("p"), 1), jet("m")) + weights(0, 3)
    top = pair(jet("p"), square(jet("A"), -1)+square(jet("B"), -1)
               + pair(jet("A"), jet("B")))
    top += pair(jet("p", 1), pair(jet("p"), jet("m")))
    top += pair(square(jet("p"), 1)+square(jet("m"), 1), jet("m", 1))
    for i in range(3):
        top += pair(jet("p", i), jet("A", 2-i)+jet("B", 2-i))
    v = weights(1, 1)
    curl = square(v, -1)
    assert curl == weights(2, 0)+weights(0, 2)
    assert mults(light) == (1, 0)
    assert mults(middle) == (0, 0)
    assert mults(top) == (4, 3)
    assert mults(pair(v, light+middle)) == (5, 2)
    assert mults(pair(curl, light)) == (3, 0)
    e = weights(1, 0)
    full = pair(e, light+middle+top)
    assert mult(full, 0, 0) == 5 and mult(full, 4, 4) == 3
    assert all(abs(i) <= 6 and abs(j) <= 4 and abs(i)+abs(j) <= 8 for i, j in full)


def contraction(p, hand):
    # Self-dual or anti-self-dual bases, columns are p contracted into B.
    a = [[0]*3 for _ in range(4)]
    for i, j, k in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
        a[0][i-1] = -p[i]
        a[i][i-1] = p[0]
        a[j][i-1] = -hand*p[k]
        a[k][i-1] = hand*p[j]
    return list(zip(*a))


def check():
    finite_group()
    counts()
    total = 0
    for p in product(range(-2, 3), repeat=4):
        if not any(p):
            continue
        for hand in (-1, 1):
            v = contraction(p, hand)
            for i, j in product(range(3), repeat=2):
                assert sum(a*b for a, b in zip(v[i], v[j])) == (i == j)*sum(x*x for x in p)
            total += 1
    print(f"Grid multiplicities 8,4,3 and rotation multiplicities 5,3,2; {total} contractions passed")


if __name__ == "__main__":
    check()

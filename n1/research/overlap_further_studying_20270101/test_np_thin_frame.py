"""Check finite jet counts and the ordered return of independent relations."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb
from random import Random

cap = 28


def count(on_shell):
    # Degree is twice the engineering weight. Color weights are -1, 0, 1.
    a = {(0, 0): 1}
    for g in range((cap-3)//2+1):
        spin = 2*(g+1)*(g+2) if on_shell else 4*comb(g+3, 3)
        curl = 2*(g+1)*(g+3) if on_shell else 4*comb(g+4, 3)-comb(g+5, 3)
        for cost, mult, odd in ((3+2*g, spin, True), (4+2*g, curl, False)):
            for col in (-1, 0, 1):
                d = defaultdict(int)
                for (w, z), m in a.items():
                    for j in range(1+(cap-w)//cost):
                        b = comb(mult, j) if odd else comb(mult+j-1, j)
                        d[w+cost*j, z+col*j] += m*b
                a = d
    for (w, z), m in a.items():
        assert a[w, -z] == m
    return [a[w, 0]-a[w, 1] for w in range(1+cap)]


raw, jet = count(False), count(True)
assert raw[6:11] == [6, 24, 85, 196, 460]
assert jet[6:10] == [6, 24, 21+24+12+12, 12*6+4*16+20]
# Independent contractions at weight 5, including the spinor pair on epsilon.
assert jet[10] == 4*24+comb(12, 2)+6*16+6*comb(4+1, 2)
ext = [sum(comb(i+3, 3)*raw[w-2*i] for i in range((w-6)//2+1))
       for w in range(cap+1)]
assert all(ext[w] >= raw[w] >= jet[w] for w in range(6, cap+1))
assert [ext[w]-jet[w] for w in (8, 9)] == [40, 136]


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


def plus(a, b):
    return tuple(tuple(x+y for x, y in zip(row, col)) for row, col in zip(a, b))


rng = Random(199)
for n in range(2, 52):
    rows = ((1, 0), (0, 1))
    direct, back = rows, rows
    correct, reversed_order = rows, rows
    for _ in range(n):
        x = Q(rng.randint(-10, 10), 11)
        y = Q(rng.randint(-10, 10), 13)
        b = ((1, x), (y, 1+x*y))
        inv = ((1+x*y, -x), (-y, 1))
        z = ((0, Q(1, 2**n)), (x*y, 0))
        direct = plus(mul(b, direct), z)
        correct = mul(correct, inv)
        reversed_order = mul(inv, reversed_order)
        back = plus(back, mul(correct, z))
    assert mul(correct, direct) == back
    assert mul(reversed_order, direct) != back
print("Thin coordinates through weight 14:", jet[6:], "50 ordered returns passed")

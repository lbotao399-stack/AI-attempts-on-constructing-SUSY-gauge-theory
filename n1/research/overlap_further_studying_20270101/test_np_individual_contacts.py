"""Koszul signs and exact contact dimensions for current insertions."""
from itertools import product
from math import factorial


def front(word, take):
    sign = 1
    left = []
    rest = []
    for j, p in word:
        if j in take:
            if p and sum(t for _, t in rest) % 2:
                sign = -sign
            left.append((j, p))
        else:
            rest.append((j, p))
    return sign, left, rest


def collapse(word, subset, name):
    sign, block, rest = front(word, subset)
    assert len(block) == len(subset)
    return sign, [(name, (1+sum(t for _, t in block)) % 2)] + rest


pairs = 0
for n in range(1, 7):
    for parity in product((0, 1), repeat=n):
        word = list(enumerate(parity))
        for i in range(n):
            sign, w = collapse(word, {i}, -1)
            back = (-1)**(sum(parity[:i])*w[0][1])
            assert sign*back == (-1)**sum(parity[:i])
        for tags in product((0, 1, 2), repeat=n):
            a, b = ({i for i, t in enumerate(tags) if t == k} for k in (1, 2))
            if not a or not b:
                continue
            x, w = collapse(word, a, -1)
            y, ba = collapse(w, b, -2)
            z, w = collapse(word, b, -2)
            t, ab = collapse(w, a, -1)
            assert ba == [ab[1], ab[0]] + ab[2:]
            assert x*y == -z*t*(-1)**(ab[0][1]*ab[1][1])
            pairs += 1

# Normal test isolates exactly one jet; its scaled form removes the same
# power from both the delta order and the output field bound.
for n in range(1, 5):
    for alpha in product(range(4), repeat=n):
        for beta in product(range(4), repeat=n):
            # Derivative at zero of x^alpha divided by alpha!
            value = 1
            for i, j in zip(alpha, beta):
                derivative = 1
                for t in range(j):
                    derivative *= i-t
                value *= derivative * 0**max(i-j, 0) // factorial(i)
            assert value == int(alpha == beta)
        for k in range(6):
            d = 9*n  # twice the ordinary dimension sum
            weight = d+1-8*(n-1)-2*(sum(alpha)+k)
            scale = 2*k+2*sum(alpha)+weight-8
            assert scale == d+9-8*(n+1)
print("Individual contacts:", pairs, "disjoint odd pairs, singleton signs and all jets")

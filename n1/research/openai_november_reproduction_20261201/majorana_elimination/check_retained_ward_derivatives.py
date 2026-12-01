"""Four-site antiperiodic Grassmann check of coset mass derivatives."""
from itertools import product

import sympy as sp


def pfaffian(matrix, slots):
    if not slots:
        return 1
    return sum((-1)**(j+1) * matrix[slots[0], slots[j]]
               * pfaffian(matrix, slots[1:j] + slots[j+1:]) for j in range(1,len(slots)))


def amplitude(matrix, word):
    if len(set(word)) < len(word):
        return 0
    rest = tuple(i for i in range(8) if i not in word)
    ordered = rest + word
    sign = (-1)**sum(i > j for k, i in enumerate(ordered) for j in ordered[k+1:])
    return sign * pfaffian(matrix, rest)


def check():
    even, odd, common = sp.symbols("even odd common")
    mass = sp.Rational(1,3)
    translation = sp.zeros(8)
    background = sp.zeros(8)
    shifts = sp.zeros(8)
    for i in range(8):
        translation[(i+2) % 8, i] = 1 if i < 6 else -1
    for j, entry in enumerate([2,3,5,7]):
        background[2*j,2*j+1] = entry
        shifts[2*j,2*j+1] = mass + (even if j % 2 == 0 else odd)
        for first, second in product(range(2), repeat=2):
            background[2*j+first,2*((j+1) % 4)+second] = (
                (j+1+2*first+second) * (-1 if j == 3 else 1))
    background -= background.T
    shifts -= shifts.T
    histories = [translation**i * background * (translation**i).T for i in range(4)]

    def raw(word, displacement=0):
        shifted = tuple((i + 2*displacement) % 8 for i in word)
        wraps = sum((i//2 + displacement)//4 for i in word)
        sign = -1 if wraps % 2 else 1
        return sp.expand(sum(sign*amplitude(h+shifts, shifted) for h in histories)/4)

    def homogeneous(value, order):
        return sp.diff(value.subs({even:common, odd:common}), common, order).subs(common,0)

    def reduced(value, order):
        if order == 0:
            return value.subs({even:0, odd:0})
        return 2*sum(sp.diff(value, even, *labels).subs({even:0, odd:0})
                     for labels in product((even,odd), repeat=order-1))

    words = [(), (6,1), (7,2)]
    direct = [raw(word) for word in words]
    averaged = [(value + raw(word,-1))/2 for word, value in zip(words,direct)]
    for value, average in zip(direct,averaged):
        for order in range(5):
            assert homogeneous(value,order) == reduced(average,order)

    vacuum, first, second = direct
    average_vacuum, average_first, average_second = averaged
    explicit = first + (mass+common)*second
    for order in range(5):
        contact = order*reduced(average_second,order-1) if order else 0
        assert homogeneous(explicit,order) == reduced(average_first+mass*average_second,order)+contact
    partition = homogeneous(vacuum,0)
    reduced_slope = ((reduced(average_first+mass*average_second,1)+reduced(average_second,0))/partition
                     - homogeneous(explicit,0)*reduced(average_vacuum,1)/partition**2)
    assert reduced_slope == homogeneous(explicit/vacuum,1) == sp.Rational(71855397,3186095138)
    assert reduced(first,1) == -sp.Rational(77,2)
    assert homogeneous(first,1) == -sp.Rational(157,4)
    print("Three raw words through order four, scalar contacts and normalized slope passed")


if __name__ == "__main__":
    check()

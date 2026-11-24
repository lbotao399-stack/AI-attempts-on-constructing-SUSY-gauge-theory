"""Exact finite checks of the signed, centered native source coefficient identities."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial


def add(target, mask, value):
    target[mask] = target.get(mask, 0) + value


def exterior_product(left, right):
    result = {}
    for a, u in left.items():
        for b, v in right.items():
            if a & b:
                continue
            crossing = sum((b & (bit - 1)).bit_count() for bit in bits(a))
            add(result, a | b, (-1) ** crossing * u * v)
    return result


def bits(mask):
    while mask:
        lowest = mask & -mask
        yield lowest
        mask ^= lowest


def partitions(seq):
    if not seq:
        yield ()
        return
    first, *rest = seq
    for blocks in partitions(rest):
        yield ((first,),) + blocks
        for index in range(len(blocks)):
            yield blocks[:index] + ((first,) + blocks[index],) + blocks[index + 1:]


def pairings(labels):
    if not labels:
        yield 1, ()
        return
    for pos in range(1, len(labels)):
        edge = (labels[0], labels[pos])
        for sign, tail in pairings(labels[1:pos] + labels[pos + 1:]):
            yield (-1) ** (pos - 1) * sign, (edge,) + tail


def mixture(coupling):
    fields = (-2, 0, 3)
    weights = (Fraction(1, 6), Fraction(1, 3), Fraction(1, 2))
    edges = list(combinations(range(8), 2))
    kernels = [
        {(i, j): (i + 2) * (j + 1) - 8
         + coupling * (s * (1 + (i + 3 * j) % 5) + s * s * ((i * j + j) % 7 - 3))
         for i, j in edges} for s in fields
    ]
    density = {}
    for weight, kernel in zip(weights, kernels):
        quadratic = {(1 << i) | (1 << j): -entry for (i, j), entry in kernel.items()}
        power = {0: 1}
        for degree in range(5):
            for mask, value in power.items():
                add(density, mask, weight * value / factorial(degree))
            power = exterior_product(power, quadratic)
    assert density.pop(0) == 1
    negative_log = {}
    power = {0: 1}
    for order in range(1, 5):
        power = exterior_product(power, density)
        for mask, value in power.items():
            add(negative_log, mask, Fraction((-1) ** order, order) * value)

    centered = {
        edge: tuple(kernel[edge] - sum(w * k[edge] for w, k in zip(weights, kernels))
                    for kernel in kernels) for edge in edges
    }
    moments = {}

    def moment(block):
        key = tuple(sorted(block))
        if key not in moments:
            value = Fraction()
            for field, weight in enumerate(weights):
                term = weight
                for edge in key:
                    term *= centered[edge][field]
                value += term
            moments[key] = value
        return moments[key]

    tested = {}
    for n in (2, 3, 4):
        for indices in combinations(range(8), 2 * n):
            predicted = Fraction()
            for sign, pairs in pairings(indices):
                cumulant = Fraction()
                for blocks in partitions(pairs):
                    term = (-1) ** (len(blocks) - 1) * factorial(len(blocks) - 1)
                    for block in blocks:
                        term *= moment(block)
                    cumulant += term
                predicted += (-1) ** (n + 1) * sign * cumulant
            mask = sum(1 << i for i in indices)
            assert predicted == negative_log[mask]
            tested[mask] = (n, predicted)
    return tested


def check_parity_tilt(count=6):
    from math import prod

    bias = Fraction(1, 13)
    coupling = Fraction(2, 7)
    signs = tuple(product((-1, 1), repeat=count))
    weights = tuple((1 + bias * prod(row)) / 2 ** count for row in signs)
    assert sum(weights) == 1
    for size in range(1, count + 1):
        for subset in combinations(range(count), size):
            moment = sum(w * prod(coupling * row[i] for i in subset)
                         for w, row in zip(weights, signs))
            assert moment == (bias * coupling ** count if size == count else 0)


def main():
    first = mixture(Fraction(1, 3))
    second = mixture(Fraction(2, 3))
    for mask, (n, value) in first.items():
        assert second[mask][1] == 2 ** n * value
    assert all(any(order == n and value for order, value in first.values()) for n in (2, 3, 4))
    check_parity_tilt()
    print("99 connected coefficients at each of two rational couplings agree with every pairing.")
    print("Quartic, sixth and eighth powers scale by 4, 8 and 16 on doubling the coupling.")
    print("All 63 nonempty sign subsets agree with the exact six-site parity tilt.")


if __name__ == "__main__":
    main()

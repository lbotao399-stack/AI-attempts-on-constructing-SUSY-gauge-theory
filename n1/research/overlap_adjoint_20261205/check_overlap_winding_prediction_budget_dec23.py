"""Exact finite comparisons for translated entropy and conditional prediction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def divergence_exponential(states, subset):
    """Exponential of count times conditional divergence from fair bits."""
    totals = Counter()
    joint = Counter()
    for bits, condition, count in states:
        totals[condition] += count
        joint[condition, tuple(bits[i] for i in subset)] += count
    return prod(Fraction(count * 2**len(subset), totals[condition]) ** count
                for (condition, _), count in joint.items())


def check_entropy():
    group = range(5)
    families = [pattern for size in range(1, 6) for pattern in combinations(group, size)]
    for offset in range(1, 8):
        states = []
        labels = Counter()
        for bits, exterior in product(product((0, 1), repeat=5), range(2)):
            label = (sum(bits) + offset * bits[1] + exterior) % 3
            count = 1 + (sum((i + 1) * bit for i, bit in enumerate(bits))
                         + offset * exterior) % 7
            states.append((bits, (exterior, label), count))
            labels[label] += count
        full = divergence_exponential(states, group)
        before = divergence_exponential([(bits, ext, n) for bits, (ext, _), n in states], group)
        total = sum(labels.values())
        label_entropy = prod(Fraction(total, count)**count for count in labels.values())
        assert before <= full <= before * label_entropy
        for pattern in families:
            translates = [tuple((shift + x) % 5 for x in pattern) for shift in group]
            assert prod(divergence_exponential(states, subset) for subset in translates) <= full**len(pattern)
    return 7 * len(families)


def check_prediction():
    circle = [(0, 0), (1, 0), (Fraction(1, 2), Fraction(1, 2)), (Fraction(1, 5), Fraction(2, 5))]
    assert all(x*x + y*y == x for x, y in circle)
    cells = list(product(range(2), range(3), range(4)))

    def square(left, right):
        return sum((x - y)**2 for x, y in zip(left, right))

    def information(distribution, keys):
        means = {}
        masses = Counter()
        for cell in cells:
            masses[cell[:keys]] += distribution[cell]
        for key, mass in masses.items():
            means[key] = tuple(sum(distribution[cell] * circle[cell[2]][axis]
                                   for cell in cells if cell[:keys] == key) / mass
                               for axis in range(2))
        loss = sum(distribution[cell] * square(circle[cell[2]], means[cell[:keys]]) for cell in cells)
        inverse_loss = 1 - sum(masses[key] * square(value, (0, 0)) / value[0]
                               for key, value in means.items())
        assert all(square(value, (0, 0)) / value[0]**2 <= 4 for value in means.values())
        return means, loss, inverse_loss

    for seed in range(1, 50):
        counts = [1 + (3*s + 7*w + 2*j + seed*(1+s+w*j)) % 13 for s, w, j in cells]
        law = dict(zip(cells, (Fraction(n, sum(counts)) for n in counts)))
        independent = {cell: sum(law[cell[0], w, cell[2]] for w in range(3)) / 3 for cell in cells}
        variation = sum(abs(law[key] - independent[key]) for key in cells) / 2
        coarse, before, inverse_before = information(law, 1)
        fine, after, inverse_after = information(law, 2)
        discarded = sum(law[cell] * square(fine[cell[:2]], coarse[cell[:1]]) for cell in cells)
        assert before == after + discarded
        assert discarded <= 8 * variation
        assert information(independent, 1)[2] == information(independent, 2)[2]
        assert 0 <= inverse_before - inverse_after <= 18 * variation
    return 49


def check_deterministic_quartets():
    for size in range(1, 129):
        real = Fraction(1, 1 + size**2)
        imaginary = size * real
        gap_squared = real**2 + imaginary**2
        assert gap_squared == real
        assert gap_squared * (1 + size**2) == 1
    return 128


if __name__ == "__main__":
    print(f"{check_entropy()} exact translated-subset entropy cases")
    print(f"{check_prediction()} exact variance and inverse-fit comparisons with null responses")
    print(f"{check_deterministic_quartets()} exact near-kernel quartet tests")
    assert Fraction(1, 16) - Fraction(1, 800) - Fraction(3, 50) == Fraction(1, 800)
    print("Exact decay exponent comparison passed")

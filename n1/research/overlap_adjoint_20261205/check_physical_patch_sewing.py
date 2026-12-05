"""Exact finite checks of the sewing mask and the based tree Haar change."""
from collections import Counter
from itertools import permutations, product
from math import comb
from fractions import Fraction


def check_lattice_forest(side):
    sites = list(product(range(side), repeat=4))
    forest = set()
    for site in sites:
        for axis in range(3):
            if site[axis]:
                parent = list(site)
                parent[axis] -= 1
                forest.add((tuple(parent), axis))
                break
        else:
            if site[3] not in (0, side - 1):
                forest.add((site, 3))
    reflected = set()
    for site, axis in forest:
        reflected_time = (-site[3] - int(axis == 3)) % side
        reflected.add((site[:3] + (reflected_time,), axis))
    assert reflected == forest
    assert len(forest) == side**4 - 2
    tree = forest | {((0, 0, 0, 0), 3)}
    neighbors = {site: [] for site in sites}
    for site, axis in tree:
        endpoint = list(site)
        endpoint[axis] = (endpoint[axis] + 1) % side
        endpoint = tuple(endpoint)
        neighbors[site].append(endpoint)
        neighbors[endpoint].append(site)
    reached = {sites[0]}
    stack = [sites[0]]
    while stack:
        for site in neighbors[stack.pop()]:
            if site not in reached:
                reached.add(site)
                stack.append(site)
    assert len(reached) == side**4
    assert 4*len(reached) - len(tree) == 3*side**4 + 1


def check_based_haar():
    group = list(permutations(range(3)))
    identity = group[0]

    def multiply(left, right):
        return tuple(left[i] for i in right)

    def inverse(element):
        return tuple(element.index(i) for i in range(3))

    # Nontrivial central transports on the tree 0->1->2, chord 2->0.
    first, second = group[1], group[2]
    frequencies = Counter()
    for a, b, chord in product(group, repeat=3):
        at_one = multiply(inverse(first), a)
        at_two = multiply(inverse(second), multiply(at_one, b))
        assert multiply(a, inverse(at_one)) == first
        assert multiply(multiply(at_one, b), inverse(at_two)) == second
        fixed_chord = multiply(at_two, chord)
        frequencies[fixed_chord] += 1
        assert multiply(identity, fixed_chord) == fixed_chord
    assert frequencies == Counter({element: len(group)**2 for element in group})


def check_series_differences():
    # Abel's difference identity with a finitely supported rational sequence.
    data = {j: Fraction(3, 5)**j / j for j in range(2, 22)}
    for z in (Fraction(-1), Fraction(1, 2), Fraction(3, 2)):
        for order in range(1, 7):
            transformed = sum(
                z**j * sum((-1)**(order-i) * comb(order, i)
                           * data.get(j+i, 0) for i in range(order+1))
                for j in range(2-order, 22)
            )
            assert transformed == (1/z - 1)**order * sum(
                value * z**j for j, value in data.items()
            )


def check_sparse_determinants():
    mass_sq = Fraction(1, 32**2)
    slope = mass_sq / (1-mass_sq)
    rotations = ((1, 0, 1), (3, 4, 5), (5, 12, 13), (8, 15, 17))
    checks = 0

    def fourth_power(trace, determinant):
        # det of the affine mass-square map on a two-dimensional Gram matrix.
        def at(level):
            shift = (level-1)*slope
            return shift**2 + shift*(1-shift)*trace + (1-shift)**2*determinant
        return at(1)**3 * at(3) / at(2)**3

    for first, second in product((Fraction(1, 4), Fraction(1, 2)), repeat=2):
        initial = fourth_power(first**2+second**2, (first*second)**2)
        for large, small in product((Fraction(1), Fraction(3, 2)),
                                    (Fraction(1, 2), Fraction(1))):
            for i, j, length in rotations:
                cosine, sine = Fraction(i, length), Fraction(j, length)
                assert cosine**2+sine**2 == 1
                trace = (first**2 * (cosine**2*large**2+sine**2*small**2)
                         + second**2 * (sine**2*large**2+cosine**2*small**2))
                after = fourth_power(trace, (first*second*large*small)**2)
                assert after <= initial * large**4
                checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in (4, 6, 8, 10):
        check_lattice_forest(n)
    check_based_haar()
    check_series_differences()
    print("4 reflected forests, 216 tree assignments and 18 Abel identities passed.")
    print(f"{check_sparse_determinants()} rational determinant envelope tests passed.")

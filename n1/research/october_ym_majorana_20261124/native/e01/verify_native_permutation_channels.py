"""Exact signed-orbit enumeration for the original native E01 spinor jets."""
from itertools import combinations, permutations, product

from sympy import Matrix, zeros


axes = tuple(range(1, 5))
planes = tuple(combinations(axes, 2))
odd = tuple((i,) for i in axes) + tuple(combinations(axes, 3))
coordinates = tuple((d, pair, out) for d, pair, out in product(axes, planes, odd))


def sign(labels):
    return (-1) ** sum(i > j for i, j in combinations(labels, 2))


def transforms(seed):
    result = dict.fromkeys(coordinates, 0)
    d, pair, out = seed
    for image in permutations(axes):
        mapping = dict(zip(axes, image))
        curv = tuple(mapping[i] for i in pair)
        spin = tuple(mapping[i] for i in out)
        key = (mapping[d], tuple(sorted(curv)), tuple(sorted(spin)))
        result[key] += sign(curv) * sign(spin)
    return result


def vector(values, cubic=0):
    return Matrix([values.get(key, 0) for key in coordinates] + [cubic])


def n_project_blade(blade):
    """Unnormalized n wedge interior_n, where n=(1,1,1,1)."""
    result = {}
    for index in range(len(blade)):
        remainder = blade[:index] + blade[index + 1 :]
        for i in axes:
            if i not in remainder:
                ordered = (i,) + remainder
                key = tuple(sorted(ordered))
                result[key] = result.get(key, 0) + (-1) ** index * sign(ordered)
    return result


def relations():
    result = [dict.fromkeys(coordinates, 0) for _ in range(6)]
    for d, pair in product(axes, planes):
        if d not in pair:
            ordered = (d,) + pair
            blade = tuple(sorted(ordered))
            result[0][d, pair, blade] += sign(ordered)
            for out, coeff in n_project_blade(blade).items():
                result[1][d, pair, out] += sign(ordered) * coeff
        else:
            out = tuple(i for i in pair if i != d)
            coeff = (-1) ** pair.index(d)
            result[2][d, pair, out] += coeff
            for i in axes:
                result[3][d, pair, (i,)] += coeff
        for index, images in ((4, {pair: 1}), (5, n_project_blade(pair))):
            for blade, coeff in images.items():
                ordered = blade + (d,)
                out = tuple(sorted(set(blade).symmetric_difference({d})))
                result[index][d, pair, out] += coeff * sign(ordered)
    return Matrix.hstack(*(vector(row, -int(index == 3)) for index, row in enumerate(result)))


def main():
    # The nonzero signed orbits have disjoint supports, hence are independent.
    covered = set()
    seeds = []
    columns = []
    for seed in coordinates:
        if seed in covered:
            continue
        row = transforms(seed)
        support = {key for key, value in row.items() if value}
        if support:
            covered.update(support)
            seeds.append(seed)
            columns.append(vector(row))
    cubic = zeros(len(coordinates) + 1, 1)
    cubic[-1] = 1
    basis = Matrix.hstack(*columns, cubic)
    assert len(seeds) == 8 and basis.rank() == 9
    exact_relations = relations()
    assert basis.row_join(exact_relations).rank() == 9
    assert exact_relations.rank() == 5
    pivots = exact_relations.row_join(basis).rref()[1]
    quotient = [seeds[i - 6] if i - 6 < len(seeds) else 'cubic' for i in pivots if i >= 6]
    assert len(quotient) == 4
    print('Orbit seeds (derivative axis, curvature plane, Clifford blade):', seeds)
    print('Bianchi/gauge/Dirac dependent relation:', list(exact_relations.nullspace()[0]))
    print('Independent quotient seeds:', quotient)

    # Binary tetrahedral central lifts have equal products of the odd characters.
    trace_types = ((1, 2), (3, 0), (8, 1))
    pure = sum(size * value * (value**3 - 2 * value) for size, value in trace_types)
    mixed = sum(size * value**2 * (value**2 - 1) for size, value in trace_types)
    assert (pure, mixed) == (0, 12)
    print('Cubic axial multiplicities, pure and mixed chirality:', pure//12, mixed//12)


if __name__ == '__main__':
    main()

"""Exact checks for open-box center averaging and the physical spin determinants."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product


def cells(lengths, degree):
    for directions in combinations(range(len(lengths)), degree):
        extents = (range(n + (axis not in directions)) for axis, n in enumerate(lengths))
        for base in product(*extents):
            yield base, directions


def boundary(cell):
    base, directions = cell
    for axis in directions:
        sides = tuple(i for i in directions if i != axis)
        shifted = list(base)
        shifted[axis] += 1
        yield base, sides
        yield tuple(shifted), sides


def span(generators):
    basis = {}
    for vector in generators:
        while vector:
            bit = vector.bit_length() - 1
            if bit not in basis:
                basis[bit] = vector
                break
            vector ^= basis[bit]
    states = [0]
    for vector in basis.values():
        states.extend(state ^ vector for state in states[:])
    return set(states)


def face_states(lengths):
    faces = list(cells(lengths, 2))
    index = {face: i for i, face in enumerate(faces)}
    stars = defaultdict(int)
    for face, i in index.items():
        for edge in boundary(face):
            stars[edge] |= 1 << i
    cubes = [sum(1 << index[face] for face in boundary(cube)) for cube in cells(lengths, 3)]
    neighbors = [0] * len(faces)
    for i in range(len(faces)):
        for cube in cubes:
            if cube & (1 << i):
                neighbors[i] |= cube
    return faces, span(stars.values()), cubes, neighbors


def components(mask, neighbors):
    while mask:
        pending = mask & -mask
        component = 0
        while pending:
            bit = pending & -pending
            adjacent = neighbors[bit.bit_length() - 1]
            component |= bit
            pending = (pending ^ bit) | (mask & adjacent & ~component)
        mask ^= component
        yield component


def cube_check():
    faces, exact, cubes, neighbors = face_states((1, 1, 1, 1))
    assert len(faces) == 24 and len(exact) == 2**17
    # Cube equations have rank seven; the exact masks exhaust their kernel.
    assert len(span(cubes)) == 2**7
    for mask in exact:
        assert all((mask & cube).bit_count() % 2 == 0 for cube in cubes)
        for component in components(mask, neighbors):
            assert component in exact and mask ^ component in exact
    return len(exact)


def free_weight_check():
    faces, states, _, neighbors = face_states((2, 1, 1))
    count = len(faces)
    weights = [Fraction(2 + i % 4, 7 + i % 3) for i in range(count)]
    # weights are exp(-2J) for a negative face, relative to a positive face.
    def weight(mask):
        value = Fraction(1)
        while mask:
            bit = mask & -mask
            value *= weights[bit.bit_length() - 1]
            mask ^= bit
        return value
    table = {mask: weight(mask) for mask in states}
    total = sum(table.values())
    for i in range(count):
        mean = sum(w if not mask & (1 << i) else -w for mask, w in table.items()) / total
        assert (1 - weights[i]) / (1 + weights[i]) <= mean <= 1
    comparisons = 0
    for reference in sorted(states)[::37]:
        seen = defaultdict(Fraction)
        for mask in states:
            for component in components(mask ^ reference, neighbors):
                ratio = table[reference ^ component] / table[reference]
                assert table[mask] == table[mask ^ component] * ratio
                seen[component] += table[mask]
                comparisons += 1
        for component, mass in seen.items():
            ratio = table[reference ^ component] / table[reference]
            assert mass <= min(1, ratio) * total
        # Changing an arbitrary link lift relabels the entire free-box sum.
        assert sum(table[mask ^ reference] for mask in states) == total
        for i in range(count):
            adjusted = sum((-1 if (mask ^ reference) >> i & 1 else 1) * table[mask ^ reference]
                           for mask in states)
            assert adjusted == sum((-1 if mask >> i & 1 else 1) * table[mask] for mask in states)
    return comparisons


def axis_checks():
    planes = list(combinations(range(4), 2))
    count = 0
    for values in product((-1, Fraction(1, 3), 1), repeat=6):
        total = sum(values)
        for axis in range(4):
            transverse = sum(axis not in plane for plane in planes)
            defects = [sum(1 - v for plane, v in zip(planes, values) if i in plane)
                       for i in range(4)]
            exponent = (-2 * transverse + sum(defects) - defects[axis]) * Fraction(1, 3)
            assert exponent >= -Fraction(2, 3) * total
            assert (-6 + sum(defects) / Fraction(2)) / 2 == -total / 2
            count += 1
    return count


def pulse_checks():
    cases = 0
    for n in range(120, 358, 3):
        t = n // 3
        d = t // 3
        k = d // 2
        for r in range(1, d):
            if k + 2 * r + 5 >= d:
                continue
            starts = (0, d, 2 * d, t)
            # Vary both profiles arbitrarily across their allowed support.
            u = [(j * j + 5 * j) % 11 - 7 for j in range(k + 2 * r + 2)]
            magnetic = [20] * n
            for start in starts:
                for j, val in enumerate(u):
                    magnetic[(start + j - r) % n] += val
            def corr(row, lag):
                return sum(val * row[(j + lag) % n] for j, val in enumerate(row))
            central, adjacent = (corr(magnetic, h) for h in (t, t + 1))
            assert corr(magnetic, t - 1) == adjacent
            diffs = [b - a for a, b in zip([0] + u, u + [0])]
            assert 2 * (central - adjacent) == sum(x * x for x in diffs)
            for signs in ((1, -1, -1, 1), (1, 1, -1, -1)):
                electric = [0] * n
                for start, sign in zip(starts, signs):
                    for j in range(k + 1):
                        electric[(start + j) % n] = sign * (1 + j % 3)
                x0, x1 = (corr(electric, h) for h in (t, t + 1))
                assert x1 == corr(electric, t - 1) and signs[-1] * x1 > 0
                # All row products here omit the same time average 1/n per row.
                f, backward, kappa = Fraction(13, 9), Fraction(2, 7), Fraction(-7, 91)
                c1 = 2 * (central + x0) * (backward - f)
                c2 = 2 * (central - x0) * (backward + f)
                tau1 = 2 * kappa * x1 * (backward - f)
                tau2 = -2 * kappa * x1 * (backward + f)
                s1 = 2 * kappa * (adjacent + x1) * (f - backward)
                s2 = -2 * kappa * (adjacent - x1) * (backward + f)
                common = 8 * kappa * x1 * (f * f - backward * backward)
                assert tau1 * s2 - tau2 * s1 == kappa * adjacent * common
                assert c1 * tau2 - c2 * tau1 == central * common
                cases += 1
    return cases


if __name__ == '__main__':
    print(cube_check(), 'open four-cube exact face assignments')
    print(free_weight_check(), 'weighted component deletions')
    print(axis_checks(), 'directional tilt comparisons')
    print(pulse_checks(), 'paired Cartan time profiles and spin determinants')

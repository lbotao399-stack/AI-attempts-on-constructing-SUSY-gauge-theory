"""Full four- and six-hop adjoint Majorana flat-background response, over Z."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


@lru_cache(None)
def spin_factor(prefix):
    # Sorted Clifford monomials use a four-bit mask. Their normalized
    # four-dimensional trace is zero except for the identity.
    if not prefix:
        return {0: 1}
    direction = prefix[-1]
    axis = direction // 2
    sign = -1 if direction % 2 == 0 else 1
    previous = spin_factor(prefix[:-1])
    out = previous.copy()
    for mask, coefficient in previous.items():
        parity = (mask >> (axis + 1)).bit_count() % 2
        key = mask ^ (1 << axis)
        out[key] = out.get(key, 0) + sign * (-1) ** parity * coefficient
    return {mask: value for mask, value in out.items() if value}


def loop_response(length):
    planes = tuple(combinations(range(4), 2))
    hessian = Counter()
    closed = 0
    spin_nonzero = 0
    for walk in product(range(8), repeat=length):
        location = [0] * 4
        current = Counter()
        for direction in walk:
            axis = direction // 2
            sign = 1 if direction % 2 == 0 else -1
            if sign < 0:
                location[axis] -= 1
            current[tuple(location), axis] += sign
            if sign > 0:
                location[axis] += 1
        if any(location):
            continue
        closed += 1
        spin_trace = 4 * spin_factor(walk).get(0, 0)
        if not spin_trace:
            continue
        spin_nonzero += 1
        # First Fourier moments of the lattice edge current determine
        # the scalar area in each constant Abelian curvature probe.
        moments = [[sum(x[j] * coeff for (x, axis), coeff in current.items()
                        if axis == i) for j in range(4)] for i in range(4)]
        assert all(sum(v for (_, axis), v in current.items() if axis == i) == 0
                   for i in range(4))
        assert all(moments[i][j] == -moments[j][i]
                   for i, j in product(range(4), repeat=2))
        areas = [moments[j][i] for i, j in planes]
        for p, a in enumerate(areas):
            for q, b in enumerate(areas):
                hessian[p, q] -= spin_trace * a * b
    diagonal = Fraction(hessian[0, 0], length)
    assert all(Fraction(hessian[p, q], length) == (diagonal if p == q else 0)
               for p, q in product(range(6), repeat=2))
    return closed, spin_nonzero, diagonal


def check_cell_curl():
    # Compare formal integer coefficients of every independent coarse link.
    def edge(base, axis):
        if base[axis] % 3 != 2:
            return Counter()
        return Counter({(tuple(x // 3 for x in base), axis): 1})

    def offset(base, axis):
        return tuple(v + (i == axis) for i, v in enumerate(base))

    cases = 0
    for base in product(range(-1, 2), repeat=4):
        coarse = tuple(x // 3 for x in base)
        for i, j in combinations(range(4), 2):
            left = edge(base, i)
            left.update(edge(offset(base, i), j))
            left.subtract(edge(offset(base, j), i))
            left.subtract(edge(base, j))
            expected = Counter()
            if base[i] % 3 == base[j] % 3 == 2:
                expected[(coarse, i)] += 1
                expected[(offset(coarse, i), j)] += 1
                expected[(offset(coarse, j), i)] -= 1
                expected[(coarse, j)] -= 1
            assert left == expected
            cases += 1
    print(f'{cases} exact fine-plaquette pullbacks on all 81 cell residues')


if __name__ == '__main__':
    check_cell_curl()
    for length in (4, 6):
        closed, active, coefficient = loop_response(length)
        print(f'{length} hops: {closed} closed walks; {active} nonzero spin traces; '
              f'full six-plane Hessian = {coefficient} times the identity')
        assert coefficient == {4: 16, 6: 1280}[length]

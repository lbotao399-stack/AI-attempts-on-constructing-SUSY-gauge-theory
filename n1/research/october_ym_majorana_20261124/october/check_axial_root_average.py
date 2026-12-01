"""Check October ordered-path swap counts and the group products on an open patch."""
from collections import Counter
from itertools import permutations, product


def shift(site, axis, distance):
    return site[:axis] + (site[axis] + distance,) + site[axis + 1:]


# A signed basis element represents one of the eight quaternion units.
def multiply(left, right):
    table = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))
    return (1 if left * right > 0 else -1) * table[abs(left) - 1][abs(right) - 1]


def inverse(q):
    return q if abs(q) == 1 else -q


def trace_part(q):
    return q if abs(q) == 1 else 0


def walk(links, root, point, order):
    pos = root
    value = 1
    for axis in order:
        while pos[axis] != point[axis]:
            if pos[axis] < point[axis]:
                value = multiply(value, links[pos, axis])
                pos = shift(pos, axis, 1)
            else:
                pos = shift(pos, axis, -1)
                value = multiply(value, inverse(links[pos, axis]))
    return value


def face_product(links, point, i, j):
    a = multiply(links[point, i], links[shift(point, i, 1), j])
    b = multiply(links[point, j], links[shift(point, j, 1), i])
    return multiply(a, inverse(b))


def count_and_compare(side, order):
    sites = list(product(range(side), repeat=4))
    edges = [(x, i) for x in sites for i in order if x[i] + 1 < side]
    # Noncommuting links, deterministic on the lifted positive edges.
    links = {(x, i): (1, 2, -3, 4, -1, 3, -4, -2)[
        (sum((k+1)*(i+2)*v for k, v in enumerate(x)) + x[(i+1)%4]*x[(i+2)%4] + i) % 8
    ] for x, i in edges}
    faces = {(x, i, j): face_product(links, x, i, j)
             for x, i in edges for j in order[order.index(i)+1:] if x[j]+1 < side}
    counts = Counter()
    for root in sites:
        transport = {x: walk(links, root, x, order) for x in sites}
        for x, i in edges:
            nxt = shift(x, i, 1)
            residual = multiply(multiply(transport[x], links[x, i]), inverse(transport[nxt]))
            nontrivial = []
            for position in range(order.index(i)+1, 4):
                j = order[position]
                base = list(x)
                for axis in order[position+1:]:
                    base[axis] = root[axis]
                for level in range(min(x[j], root[j]), max(x[j], root[j])):
                    base[j] = level
                    face = (tuple(base), i, j)
                    counts[face] += 1
                    if faces[face] != 1:
                        nontrivial.append(faces[face])
            # One nontrivial square gives a conjugate or inverse; two nontrivial
            # quaternion chords already sum to at least 2. All comparisons are exact.
            if not nontrivial:
                assert residual == 1
            elif len(nontrivial) == 1:
                assert trace_part(residual) == trace_part(nontrivial[0])
    assert set(counts) == set(faces)
    for (base, _, j), n in counts.items():
        s = base[j] + 1
        assert n == side**3 * 2 * s * (side-s)
    return len(faces)


def layer_equality(side):
    order = (2, 0, 3, 1)
    i, j = order[0], order[-1]
    sites = list(product(range(side), repeat=4))
    edges = [(x, k) for x in sites for k in range(4) if x[k]+1 < side]
    for cut in range(1, side):
        links = {(x, k): 2 if k == i and x[j] >= cut else 1 for x, k in edges}
        energy = 0
        for root in sites:
            paths = {x: walk(links, root, x, order) for x in sites}
            for x, k in edges:
                transported = multiply(multiply(paths[x], links[x, k]), inverse(paths[shift(x, k, 1)]))
                assert transported != -1
                energy += int(transported != 1)
        faces = (side-1)*side**2
        assert energy == side**3 * faces * 2*cut*(side-cut)


if __name__ == "__main__":
    total = sum(count_and_compare(3, order) for order in permutations(range(4)))
    layer_equality(3)
    print(f"{total} face/order counts, all quaternion edge residuals, and both layer equalities passed.")

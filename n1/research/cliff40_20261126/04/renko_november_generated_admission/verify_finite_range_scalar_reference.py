"""Exact finite algebra for the finite-range scalar-reference argument.

Run with Python's standard library: python -I -B <this file>.
These checks do not evaluate or simulate the physical coarse-field integral.
"""

from collections import Counter, deque
from fractions import Fraction as Q
from itertools import product


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), Q(0))


def solve(matrix, rhs):
    """Solve a nonsingular rational square system by elimination."""
    n = len(rhs)
    rows = [[Q(v) for v in row] + [Q(value)]
            for row, value in zip(matrix, rhs)]
    assert len(rows) == n and all(len(row) == n + 1 for row in rows)
    for col in range(n):
        pivot = next(row for row in range(col, n) if rows[row][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = rows[col][col]
        rows[col] = [value / scale for value in rows[col]]
        for row in range(col + 1, n):
            scale = rows[row][col]
            if scale:
                rows[row] = [a - scale * b
                             for a, b in zip(rows[row], rows[col])]
    answer = [Q(0)] * n
    for row in range(n - 1, -1, -1):
        answer[row] = rows[row][-1] - dot(rows[row][row + 1:n],
                                                answer[row + 1:n])
    return answer


def box_graph(coordinates):
    vertices = list(product(*coordinates))
    vertex_set = set(vertices)
    edges = []
    for vertex in vertices:
        for direction in range(len(coordinates)):
            neighbor = list(vertex)
            neighbor[direction] += 1
            neighbor = tuple(neighbor)
            if neighbor in vertex_set:
                edges.append((vertex, neighbor))
    return vertices, edges


def tree_and_cycles(vertices, edges, root, marked):
    adjacency = {vertex: [] for vertex in vertices}
    for edge, (source, target) in enumerate(edges):
        adjacency[source].append((target, edge, 1))
        adjacency[target].append((source, edge, -1))
    for neighbors in adjacency.values():
        neighbors.sort(key=lambda item: (item[1] != marked, item[1]))
    parents = {root: None}
    tree = set()
    pending = deque([root])
    while pending:
        source = pending.popleft()
        for target, edge, sign in adjacency[source]:
            if target not in parents:
                parents[target] = (source, edge, sign)
                tree.add(edge)
                pending.append(target)
    assert len(parents) == len(vertices) and marked in tree

    def path(vertex):
        word = []
        while vertex != root:
            parent, edge, sign = parents[vertex]
            word.append((edge, sign))
            vertex = parent
        return list(reversed(word))

    words, rows = [], []
    for edge, (source, target) in enumerate(edges):
        if edge in tree:
            continue
        word = path(source) + [(edge, 1)] + [
            (index, -sign) for index, sign in reversed(path(target))]
        row = [Q(0)] * len(edges)
        for index, sign in word:
            row[index] += sign
        words.append(word)
        rows.append(row)
    assert len(rows) == len(edges) - len(vertices) + 1
    return tree, words, rows


def electrical_potential(vertices, edges, source, target):
    free = [vertex for vertex in vertices if vertex != source]
    index = {vertex: row for row, vertex in enumerate(free)}
    matrix = [[Q(0)] * len(free) for _ in free]
    rhs = [Q(-1) if vertex == target else Q(0) for vertex in free]
    for x, y in edges:
        if x != source:
            matrix[index[x]][index[x]] += 1
        if y != source:
            matrix[index[y]][index[y]] += 1
        if x != source and y != source:
            matrix[index[x]][index[y]] -= 1
            matrix[index[y]][index[x]] -= 1
    solution = solve(matrix, rhs)
    return {source: Q(0), **dict(zip(free, solution))}


def graph_certificate(vertices, edges, source, target):
    marked = edges.index((source, target))
    tree, words, cycles = tree_and_cycles(vertices, edges, source, marked)
    gram = [[dot(x, y) for y in cycles] for x in cycles]
    incidence = [row[marked] for row in cycles]
    coefficients = solve(gram, incidence)
    projection = [sum((a * row[e] for a, row in zip(coefficients, cycles)),
                      Q(0)) for e in range(len(edges))]
    c_value = dot(incidence, coefficients)
    assert dot(projection, projection) == projection[marked] == c_value

    potential = electrical_potential(vertices, edges, source, target)
    resistance = potential[source] - potential[target]
    residual = [Q(edge == marked) - potential[x] + potential[y]
                for edge, (x, y) in enumerate(edges)]
    assert residual == projection
    assert dot(residual, residual) == c_value == 1 - resistance
    divergence = {vertex: Q(0) for vertex in vertices}
    for value, (x, y) in zip(residual, edges):
        divergence[x] += value
        divergence[y] -= value
    assert all(value == 0 for value in divergence.values())
    assert all(dot(row, residual) == row[marked] for row in cycles)
    return {
        "vertices": vertices, "edges": edges, "marked": marked,
        "tree": tree, "words": words, "cycles": cycles,
        "a": coefficients, "c": c_value, "resistance": resistance,
        "potential": potential,
    }


def check_graphs():
    source = (0, 0, 0, 0)
    target = (1, 0, 0, 0)
    vertices, edges = box_graph([range(2)] * 4)
    assert len(vertices) == 16 and len(edges) == 32
    small = graph_certificate(vertices, edges, source, target)
    assert small["resistance"] == Q(15, 32)
    assert small["c"] == Q(17, 32)

    outer_a, outer_b = (0, -1, 0, 0), (1, -1, 0, 0)
    extended = graph_certificate(
        vertices + [outer_a, outer_b],
        edges + [(source, outer_a), (outer_a, outer_b), (outer_b, target)],
        source, target)
    assert extended["resistance"] == Q(15, 37)
    assert extended["c"] == Q(22, 37)
    gap = extended["c"] - small["c"]
    assert gap == Q(75, 1184)
    voltage = small["potential"][source] - small["potential"][target]
    resistance_drop = voltage ** 2 / (3 + small["resistance"])
    assert small["resistance"] - extended["resistance"] == resistance_drop
    assert resistance_drop == gap
    print("Graph projection: H V=16 E=32 cycles=17; F V=18 E=35 cycles=18")
    print("Exact R_H=15/32, c_H=17/32; R_F=15/37, c_F=22/37; gap=75/1184")
    print("Verified both Gram projections, electrical residuals, and rank-one update")
    return small, extended


def check_symmetric_box():
    """Eight orbits: two left x1 slices and k nonzero transverse entries."""
    matrix = [[Q(0)] * 8 for _ in range(8)]
    rhs = [Q(0)] * 8
    for side in range(2):
        for k in range(4):
            row = 4 * side + k
            matrix[row][row] = (7 if side == 0 else 9) - k
            matrix[row][4 * (1 - side) + k] = -1
            if k < 3:
                matrix[row][row + 1] = -2 * (3 - k)
            if k:
                matrix[row][row - 1] = -k
    rhs[4] = 1
    values = solve(matrix, rhs)
    assert all(value > 0 for value in values)
    vertices, edges = box_graph([range(-1, 3)] + [range(-1, 2)] * 3)
    assert len(vertices) == 108 and len(edges) == 297

    def voltage(vertex):
        k = sum(coordinate != 0 for coordinate in vertex[1:])
        x1 = vertex[0]
        side = 0 if x1 in (-1, 2) else 1
        sign = 1 if x1 in (-1, 0) else -1
        return sign * values[4 * side + k]

    laplacian = {vertex: Q(0) for vertex in vertices}
    for x, y in edges:
        difference = voltage(x) - voltage(y)
        laplacian[x] += difference
        laplacian[y] -= difference
    source, target = (0, 0, 0, 0), (1, 0, 0, 0)
    for vertex, value in laplacian.items():
        assert value == int(vertex == source) - int(vertex == target)
    a, c = (-1, 1, 0, 0), (2, 1, 0, 0)
    boundary_difference = voltage(a) - voltage(c)
    assert boundary_difference == 2 * values[1] > 0
    outside_path = [a, (-1, 2, 0, 0), (0, 2, 0, 0),
                    (1, 2, 0, 0), (2, 2, 0, 0), c]
    assert all(vertex not in set(vertices) for vertex in outside_path[1:-1])
    assert all(sum(abs(x - y) for x, y in zip(a0, a1)) == 1
               for a0, a1 in zip(outside_path, outside_path[1:]))
    print("Symmetric R=1 box: 8 rational unknowns; all 108 Kirchhoff equations verified")
    print(f"Boundary voltage difference={boundary_difference}>0; exterior path length=5")


ZERO = (Q(0),) * 4
ONE = (Q(1), Q(0), Q(0), Q(0))


def qadd(x, y):
    return tuple(a + b for a, b in zip(x, y))


def qscale(value, quaternion):
    return tuple(value * x for x in quaternion)


def qconj(quaternion):
    return (quaternion[0],) + tuple(-x for x in quaternion[1:])


def qmul(x, y):
    w, a, b, c = x
    v, d, e, f = y
    return (w * v - a * d - b * e - c * f,
            w * d + a * v + b * f - c * e,
            w * e - a * f + b * v + c * d,
            w * f + a * e - b * d + c * v)


def adjoint(quaternion, axis):
    return qmul(qmul(quaternion, axis), qconj(quaternion))


def rational_unit(parameters):
    parameters = tuple(Q(value) for value in parameters)
    square = dot(parameters, parameters)
    return ((1 - square) / (1 + square),) + tuple(
        2 * value / (1 + square) for value in parameters)


def quaternion_samples():
    parameters = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
                  (Q(1, 2), Q(1, 3), 0), (1, 2, -1),
                  (Q(-2, 3), Q(1, 4), Q(2, 5)), (2, -3, 1)]
    samples = [rational_unit(values) for values in parameters]
    samples.append(qscale(-1, ONE))
    assert all(dot(value, value) == 1 for value in samples)
    return samples


AXES = [(Q(0), Q(1), Q(0), Q(0)), (Q(0), Q(0), Q(1), Q(0)),
        (Q(0), Q(0), Q(0), Q(1)),
        (Q(0), Q(3, 5), Q(4, 5), Q(0)),
        (Q(0), Q(1, 3), Q(2, 3), Q(2, 3))]


def check_quaternion_bounds(samples):
    pairs = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1)),
             (Q(2, 3), Q(-5, 7)), (Q(-3, 2), Q(-4, 3)),
             (Q(5), Q(2)), (Q(1, 2), Q(1, 2))]
    norm_checks = price_checks = 0
    for z in samples:
        for axis in AXES:
            assert dot(axis, axis) == 1 and axis[0] == 0
            rotated = adjoint(z, axis)
            displacement = qadd(axis, qscale(-1, rotated))
            square = dot(displacement, displacement)
            chord_square = 2 * (1 - z[0])
            assert square == 4 * (dot(z[1:], z[1:]) - dot(z[1:], axis[1:]) ** 2)
            assert square <= 4 * chord_square
            price_checks += 1
            for left, right in pairs:
                vector = qadd(qscale(left, axis), qscale(-right, rotated))
                assert dot(vector, vector) == (left - right) ** 2 + left * right * square
                for g in samples[:2]:
                    assert dot(adjoint(g, vector), adjoint(g, vector)) == dot(vector, vector)
                norm_checks += 1
    print(f"Quaternion B-norm identities={norm_checks}; adjoint-price bounds={price_checks}")


def dual_product(x, y):
    value_x, derivative_x = x
    value_y, derivative_y = y
    return (qmul(value_x, value_y),
            qadd(qmul(derivative_x, value_y), qmul(value_x, derivative_y)))


def evaluate_word(word, links, marked, axis):
    result = (ONE, ZERO)
    for edge, sign in word:
        value = links[edge]
        derivative = qmul(axis, value) if edge == marked else ZERO
        if sign == -1:
            value, derivative = qconj(value), qconj(derivative)
        result = dual_product(result, (value, derivative))
    return result


def check_root_loop_derivatives(graph, samples):
    counts = Counter()
    marked = graph["marked"]
    for seed in range(3):
        links = [samples[(3 * edge + seed) % len(samples)]
                 for edge in range(len(graph["edges"]))]
        for axis in AXES:
            for original in graph["words"]:
                for word in (original, [(edge, -sign) for edge, sign in reversed(original)]):
                    occurrences = [(position, sign) for position, (edge, sign)
                                   in enumerate(word) if edge == marked]
                    if not occurrences:
                        case = "absent"
                    elif occurrences == [(0, 1)]:
                        case = "first-positive"
                    elif occurrences == [(len(word) - 1, -1)]:
                        case = "last-negative"
                    else:
                        assert occurrences == [(0, 1), (len(word) - 1, -1)]
                        case = "conjugating-pair"
                    value, derivative = evaluate_word(word, links, marked, axis)
                    incidence = sum(sign for _, sign in occurrences)
                    assert dot(derivative[1:], axis[1:]) == incidence * value[0]
                    counts[case] += 1
    assert set(counts) == {"absent", "first-positive", "last-negative", "conjugating-pair"}
    print(f"Exact root-loop dual derivatives={sum(counts.values())}: "
          + ", ".join(f"{case}={counts[case]}" for case in sorted(counts)))


def check_threshold_algebra(small, extended):
    c_h, c_f = small["c"], extended["c"]
    gap = c_f - c_h
    checks = 0
    for constant in (Q(1, 7), Q(1), Q(7, 3), Q(17)):
        threshold = gap / (2 * constant)
        for factor in (Q(1, 8), Q(1, 4), Q(1, 2), Q(1), Q(3, 2), Q(2)):
            penalty = threshold * factor * constant
            exact_lower = c_f ** 2 / (c_f + penalty) - c_h
            linear_lower = gap - penalty
            assert exact_lower - linear_lower == penalty ** 2 / (c_f + penalty)
            assert exact_lower >= linear_lower
            if factor <= 1:
                assert exact_lower >= gap / 2
            checks += 1
    assert c_f ** 2 / c_f - c_h == gap  # D=0 has no small-p restriction.
    print(f"Exact rational threshold checks={checks}; D=0 identity also verified")


def main():
    small, extended = check_graphs()
    check_symmetric_box()
    samples = quaternion_samples()
    check_quaternion_bounds(samples)
    check_root_loop_derivatives(extended, samples)
    check_threshold_algebra(small, extended)
    print("PASS: exact finite algebra only; no physical integral was numerically evaluated")


if __name__ == "__main__":
    main()

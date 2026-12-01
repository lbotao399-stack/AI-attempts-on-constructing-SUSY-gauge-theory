from itertools import product


def internal(vertex):
    return vertex not in ("x", "y")


def radial_sum(degree):
    return max(4 - degree, 0)


def power_of_zone(edges, assignment):
    if not assignment:
        return -sum(degree for _, _, degree in edges), False
    if len(assignment) == 1:
        (vertex, zone), = assignment.items()
        short = 0
        long = 0
        for left, right, degree in edges:
            if vertex not in (left, right):
                long += degree
            elif zone in (left, right):
                short += degree
            else:
                long += degree
        endpoint = zone in ("x", "y") and -long + radial_sum(short) > -7
        return -long + radial_sum(short), endpoint

    short_by_vertex = dict.fromkeys(assignment, 0)
    long = 0
    middle_degree = None
    for left, right, degree in edges:
        if internal(left) and internal(right):
            middle_degree = degree
            continue
        if internal(right):
            left, right = right, left
        if internal(left) and assignment[left] == right:
            short_by_vertex[left] += degree
        else:
            long += degree
    a, b = short_by_vertex.values()
    first, second = assignment.values()
    if first == second == "far":
        return -long + 4 + radial_sum(middle_degree), False
    if first == second:
        degree = a + b + middle_degree
        return -long + max(8 - degree, 0), degree > 8
    if "far" not in (first, second):
        return -long - middle_degree + radial_sum(a) + radial_sum(b), False
    return -long + radial_sum(a + b) + radial_sum(middle_degree), False


def add_derivative(edges, which):
    return [
        (left, right, degree + (index == which))
        for index, (left, right, degree) in enumerate(edges)
    ]


def check_graph(name, vertices, edges, cubic_edge_choices=()):
    choices = cubic_edge_choices or (None,)
    tested = 0
    local = 0
    for choice in choices:
        graph = add_derivative(edges, choice)
        for zones in product(("x", "y", "far"), repeat=len(vertices)):
            assignment = dict(zip(vertices, zones))
            power, endpoint = power_of_zone(graph, assignment)
            if endpoint:
                local += 1
                continue
            assert power <= -7, (name, graph, assignment, power)
            tested += 1
            # Translate exactly the internal variables assigned to the varied source.
            shifted = {"x", *(node for node, zone in assignment.items() if zone == "x")}
            for index, (left, right, _) in enumerate(graph):
                if (left in shifted) == (right in shifted):
                    continue
                derived = add_derivative(graph, index)
                shifted_power, _ = power_of_zone(derived, assignment)
                assert shifted_power <= -8, (name, derived, assignment, shifted_power)
    print(f"{name}: {local} local sectors, {tested} short-sum power bounds")


if __name__ == "__main__":
    check_graph("F2 F2", [], [("x", "y", 7)])
    check_graph(
        "F2 F1 gauge cubic", ["w"],
        [("x", "w", 4), ("w", "y", 3), ("x", "y", 3)], (0, 1),
    )
    check_graph(
        "F2 F1 D1", ["u"],
        [("x", "u", 5), ("u", "y", 3), ("x", "y", 3)],
    )
    check_graph("F1 F1 D2", ["u"], [("x", "u", 6), ("u", "y", 6)])
    check_graph(
        "crossed D1 D1", ["u", "v"],
        [("x", "u", 3), ("u", "y", 3), ("u", "v", 3),
         ("x", "v", 3), ("v", "y", 3)],
    )
    check_graph(
        "D1 gauge cubic", ["u", "w"],
        [("x", "u", 3), ("u", "y", 3), ("u", "w", 2),
         ("x", "w", 3), ("w", "y", 3)], (2, 3, 4),
    )

"""Exact direction-tree counts and invertible frame changes on quaternion links."""

from itertools import combinations, product
from random import Random
import json


AXES = tuple(range(4))
PLANES = tuple(combinations(AXES, 2))


def rooted_tree(edges):
    parent = {0: None}
    order = [0]
    for vertex in order:
        for i, j in edges:
            if vertex not in (i, j):
                continue
            other = j if i == vertex else i
            if other not in parent:
                parent[other] = vertex
                order.append(other)
    return (parent, order) if len(order) == 4 else None


def component_count(edges):
    groups = [{i} for i in AXES]
    for i, j in edges:
        left = next(group for group in groups if i in group)
        right = next(group for group in groups if j in group)
        if left != right:
            groups.remove(right)
            left.update(right)
    return len(groups)


# Magnitudes 1,2,3,4 code the basis 1,i,j,k; signs are ordinary negatives.
TABLE = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))


def multiply(*factors):
    result = 1
    for factor in factors:
        sign = 1 if result * factor > 0 else -1
        result = sign * TABLE[abs(result) - 1][abs(factor) - 1]
    return result


def inverse(element):
    return element if abs(element) == 1 else -element


def step(x, direction, n):
    y = list(x)
    y[direction] = (y[direction] + 1) % n
    return tuple(y)


def face(links, x, i, j, n):
    return multiply(links[x, i], links[step(x, i, n), j],
                    inverse(links[step(x, j, n), i]), inverse(links[x, j]))


def check_chain(links, sites, rooted, n):
    parent, order = rooted
    recovered = {(x, 0): links[x, 0] for x in sites}
    for j in order[1:]:
        i = parent[j]
        for x in sites:
            if x[i] == 0:
                recovered[x, j] = links[x, j]
            if x[i] == n - 1:
                continue
            p = face(links, x, i, j, n)
            recovered[step(x, i, n), j] = multiply(
                inverse(recovered[x, i]), p, recovered[x, j], recovered[step(x, j, n), i])
    assert recovered == links


def check_frames(links, sites, rooted, n):
    parent, order = rooted
    frames, rims = {}, {}
    for i in AXES:
        for x in sites:
            y = step(x, i, n)
            if x[i] == 0:
                frames[x, i] = 1
            if x[i] == n - 1:
                rims[x, i] = multiply(inverse(frames[x, i]), links[x, i], frames[y, i])
            else:
                frames[y, i] = multiply(inverse(links[x, i]), frames[x, i])
    restored = {}
    for x in sites:
        restored[x, 0] = frames[x, 0]
        for j in order[1:]:
            i = parent[j]
            relative = multiply(inverse(frames[x, i]), frames[x, j])
            restored[x, j] = multiply(restored[x, i], relative)
    recovered = {(x, i): multiply(restored[x, i], rims.get((x, i), 1),
                                 inverse(restored[step(x, i, n), i]))
                 for x in sites for i in AXES}
    assert recovered == links
    for x in sites:
        for i, j in PLANES:
            xi, xj = step(x, i, n), step(x, j, n)
            xij = step(xi, j, n)
            corners = multiply(
                rims.get((x, i), 1), inverse(frames[xi, i]), frames[xi, j],
                rims.get((xi, j), 1), inverse(frames[xij, j]), frames[xij, i],
                inverse(rims.get((xj, i), 1)), inverse(frames[xj, i]), frames[xj, j],
                inverse(rims.get((x, j), 1)), inverse(frames[x, j]), frames[x, i])
            assert corners == multiply(inverse(frames[x, i]), face(links, x, i, j, n), frames[x, i])


def main():
    trees = [edges for edges in combinations(PLANES, 3) if rooted_tree(edges)]
    assert len(trees) == 16
    for values in product(range(3), repeat=6):
        weights = dict(zip(PLANES, values))
        maximum = max(sum(weights[e] for e in tree) for tree in trees)
        assert maximum == sum(4 - component_count([e for e in PLANES if weights[e] >= level])
                              for level in (1, 2))
        for tree in trees:
            if sum(weights[e] for e in tree) != maximum:
                continue
            for e in PLANES:
                heavier = [edge for edge in tree if weights[edge] >= weights[e]]
                assert component_count(heavier) == component_count(heavier + [e])
    rng = Random(20261125)
    sequence_count = face_checks = box_checks = 0
    for n in (2, 3, 4):
        sites = list(product(range(n), repeat=4))
        links = {(x, i): rng.choice((-4, -3, -2, -1, 1, 2, 3, 4))
                 for x in sites for i in AXES}
        for tree in trees:
            rooted = rooted_tree(tree)
            check_chain(links, sites, rooted, n)
            check_frames(links, sites, rooted, n)
            sequence_count += 1
            face_checks += 6 * n**4
        for b in range(2, n + 1):
            for i, j in PLANES:
                faces = sum(max(x) < b and x[i] + 1 < b and x[j] + 1 < b for x in sites)
                interior = sum(min(x) > 0 and max(x) < b for x in sites)
                assert faces == (b - 1)**2 * b**2 and interior == (b - 1)**4
                box_checks += 1
        assert 4 * n**3 + sum(sum(xi > 0 for xi in x) for x in sites if min(x) == 0) <= 20 * n**3
    print(json.dumps({"direction_trees": len(trees), "weight_assignments": 3**6,
                      "quaternion_chain_and_frame_round_trips": sequence_count,
                      "four_corner_and_rim_word_identities": face_checks,
                      "local_box_orientation_counts": box_checks}, sort_keys=True))


if __name__ == "__main__":
    main()

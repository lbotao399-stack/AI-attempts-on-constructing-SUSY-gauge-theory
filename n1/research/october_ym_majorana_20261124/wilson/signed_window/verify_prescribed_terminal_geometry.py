"""Every signed forest offset, private edge, periodic word, and gap example."""

from collections import Counter, defaultdict
from itertools import combinations, product

import sympy as sp


def step(base, axis, sign, n):
    end = list(base)
    end[axis] = (end[axis] + sign) % n
    return tuple(end)


def signed_word(base, steps, n):
    edges = []
    for axis, sign in steps:
        end = step(base, axis, sign, n)
        edges.append((base if sign == 1 else end, axis))
        base = end
    return base, edges


def forest(edge):
    point, axis = edge
    return point[axis] % 3 < 2 and all(point[k] % 3 == 0 for k in range(axis+1, 4))


def check(n=6):
    count = 0
    plaquette_sites = defaultdict(set)
    offsets_signs = set()
    edge_incidence = Counter()
    for x in product(range(n), repeat=4):
        offset = tuple(a % 3 for a in x)
        for axis in range(4):
            _, edges = signed_word(x, [(axis, 1)] * 3, n)
            edge_incidence.update(edges)
        for signs in product((-1, 1), repeat=4):
            if any((a + s) % 3 == 0 for a, s in zip(x, signs)):
                continue
            offsets_signs.add((offset, signs))
            all_edges = []
            private = []
            for mu, nu in combinations(range(4), 2):
                end, edges = signed_word(x, [(mu, signs[mu]), (nu, signs[nu]),
                                             (mu, -signs[mu]), (nu, -signs[nu])], n)
                assert end == x
                own = edges[2]
                assert own[1] == mu and own[0][nu] % 3 != 0 and not forest(own)
                all_edges.extend(edges)
                private.append(own)
                plaquette_sites[x].update(edges)
            hits = Counter(all_edges)
            assert len(set(private)) == 6 and all(hits[p] == 1 for p in private)
            count += 1
    assert len(offsets_signs) == 256
    assert len(edge_incidence) == 4 * n**4 and set(edge_incidence.values()) == {3}
    by_residue = defaultdict(list)
    for x in plaquette_sites:
        by_residue[tuple(a % 3 for a in x)].append(x)
    for group in by_residue.values():
        for x, y in combinations(group, 2):
            assert plaquette_sites[x].isdisjoint(plaquette_sites[y])
    ntrees = sum(forest((x, axis)) for x in product(range(3), repeat=4) for axis in range(4))
    assert ntrees == 80
    # Explicit physical 81-path connectors are all in their root forest.
    for r in product(range(3), repeat=4):
        root_steps = [(axis, 1) for axis in range(4) for _ in range(r[axis])]
        _, edges = signed_word((0, 0, 0, 0), root_steps, n)
        assert all(forest(e) for e in edges)
    return count


def comparison_field():
    eye = sp.eye(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    first = sp.I * pauli[0]
    adjoint = []
    for axis in (1, 2):
        second = (eye + sp.I * pauli[axis]) / sp.sqrt(2)
        comm = sp.simplify(first * second * first.H * second.H)
        assert comm == -sp.I * pauli[axis]
        adjoint.append(sp.Matrix(3, 3, lambda i, j: sp.trace(
            pauli[i] * comm * pauli[j] * comm.H) / 2))
    stack = (adjoint[0]-sp.eye(3)).col_join(adjoint[1]-sp.eye(3))
    assert sorted((stack.T * stack).eigenvals().items()) == [(4, 2), (8, 1)]


if __name__ == "__main__":
    cases = check()
    comparison_field()
    print(f"PASS: all 256 admissible signed offsets, {cases} periodic stars, "
          "six private mutable edges per star, disjoint residues, "
          "three kernel occurrences per link, squared comparison gap 4.")

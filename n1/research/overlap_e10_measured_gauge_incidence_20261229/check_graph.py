"""Finite group tests of shared paths, forest rotations and leaf pruning."""
from collections import Counter
from itertools import permutations, product, combinations


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def perm_comp(a, b):
    return tuple(a[i] for i in b)


def quat_comp(a, b):
    # Q8 inside SU(2), coefficients in the order 1,i,j,k.
    x, y, z, t = a
    w, u, v, s = b
    return (x*w - y*u - z*v - t*s, x*u + y*w + z*s - t*v,
            x*v - y*s + z*w + t*u, x*s + y*v - z*u + t*w)


def group_checks(elements, compose):
    n = len(elements)
    idx = {a: i for i, a in enumerate(elements)}
    mul = [[idx[compose(a, b)] for b in elements] for a in elements]
    I = next(i for i in range(n) if mul[i] == list(range(n)))
    inv = [row.index(I) for row in mul]
    G = range(n)
    check(any(mul[a][b] != mul[b][a] for a, b in product(G, repeat=2)), "commuting test")
    for i, j, k in product(G, repeat=3):
        check(mul[mul[i][j]][k] == mul[i][mul[j][k]], "associativity")

    def chain(*word):
        x = I
        for g in word:
            x = mul[x][g]
        return x

    def reads(g):
        return g, inv[g], chain(g, n - 1, g), chain(inv[g], 1, g)

    target = Counter(map(reads, G))
    for l, r in product(G, repeat=2):
        check(target == Counter(reads(chain(l, a, r)) for a in G), "common forward")
        check(target == Counter(reads(chain(l, inv[a], r)) for a in G), "common reverse")
        check({(chain(a, l), chain(inv[l], b), chain(a, b)) for a, b in product(G, repeat=2)}
              == {(a, b, chain(a, b)) for a, b in product(G, repeat=2)}, "through junction")
    check(sum(chain(g, inv[g]) == I for g in G) == n, "preserve inverse")
    check(sum(chain(g, inv[h]) == I for g, h in product(G, repeat=2)) < n*n, "independent copies")

    def rotate(a, g, b):
        return chain(a, g, inv[b])

    # Endpoint forest with the one fixed product x y to a protected vertex.
    # The two lower children can have coincident initial products.
    rows = 0
    for x, y, z in product(G, repeat=3):
        xy = mul[x][y]
        seen = Counter((rotate(I, x, a), rotate(a, y, I), rotate(a, z, b))
                       for a, b in product(G, repeat=2))
        expected = Counter((g, chain(inv[g], xy), u) for g, u in product(G, repeat=2))
        check(seen == expected, "one fixed leaf")
        all_edges = {(rotate(I, x, a), rotate(a, y, c), rotate(a, z, b))
                     for a, b, c in product(G, repeat=3)}
        check(len(all_edges) == n**3, "three independent edges after rotations")
        rows += n**3
    if compose is quat_comp:
        check(sum(2*elements[chain(g, inv[g])][0] for g in G) == 2*n, "SU2 trace")
        check(sum(2*elements[chain(g, inv[h])][0] for g, h in product(G, repeat=2)) == 0,
              "independent SU2 trace")
        check({2*elements[g][0] for g in G} == {-2, 0, 2}, "detect small loop")
    return rows


def prune(edges, protected, backwards):
    live = list(edges)
    while True:
        deg = Counter(v for e in live for v in e)
        choices = [e for e in live if any(deg[v] == 1 and v not in protected for v in e)]
        if not choices:
            return frozenset(live)
        live.remove(choices[-1 if backwards else 0])


def core_checks():
    V = list(range(5))
    edges = list(combinations(V, 2))
    count = empty = 0
    for mask in range(1 << len(edges)):
        sub = [e for i, e in enumerate(edges) if (mask >> i) & 1]
        for b in range(1 << len(V)):
            p = {v for v in V if (b >> v) & 1}
            left = prune(sub, p, False)
            right = prune(sub, p, True)
            check(left == right, ("deletion order", sub, p))
            # Acyclic with at most one protected point per component
            # iff merging all protected points preserves acyclicity.
            color = {v: -1 if v in p else v for v in V}
            acyclic = True
            for x, y in sub:
                a, c = color[x], color[y]
                if a == c:
                    acyclic = False
                    break
                color = {v: a if t == c else t for v, t in color.items()}
            check(acyclic == (not left), ("forest criterion", sub, p))
            empty += not left
            count += 1
    check(prune([(0, 0), (0, 1)], set(), False) == {(0, 0)}, "loop incidence")
    check(prune([(0, 1), (1, 2)], {0, 2}, False) == {(0, 1), (1, 2)}, "protected bridge")
    return count, empty


if __name__ == "__main__":
    q8 = [tuple(s * int(i == j) for j in range(4)) for i in range(4) for s in (1, -1)]
    print("PASS S3 and Q8 forest rotations",
          group_checks(list(permutations(range(3))), perm_comp), group_checks(q8, quat_comp),
          "labeled graphs and empty cores", *core_checks())

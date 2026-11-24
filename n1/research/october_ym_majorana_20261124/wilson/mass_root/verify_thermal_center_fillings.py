"""Replay every rooted edge and wrapping-cycle commutator on the thermal 3^4 torus."""

from collections import Counter
from itertools import combinations, product


def inverse(word):
    return tuple(-s for s in reversed(word))


def root_path(x):
    return tuple(axis+1 for axis, coord in enumerate(x) for _ in range(coord))


def move(x, s, n):
    a = abs(s)-1
    y = list(x)
    y[a] = (y[a]+(1 if s > 0 else -1)) % n
    return tuple(y)


def edge(base, s, n):
    return (base if s > 0 else move(base, s, n), abs(s)-1)


def boundary(word, n):
    base = (0, 0, 0, 0)
    chain = Counter()
    for s in word:
        chain[edge(base, s, n)] += 1 if s > 0 else -1
        base = move(base, s, n)
    assert base == (0, 0, 0, 0)
    return chain


def fill(word, n):
    """Each recorded swap is one square; its surrounding prefix is the conjugator."""
    before = boundary(word, n)
    w = list(word)
    area = []
    while True:
        changed = False
        for i in range(len(w)-1):
            a, b = w[i:i+2]
            if a == -b:
                del w[i:i+2]
                changed = True
                break
            if abs(a) > abs(b):
                prefix = tuple(w[:i])
                plaquette = prefix + (a, b, -a, -b) + inverse(prefix)
                area.append(plaquette)
                w[i:i+2] = b, a
                changed = True
                break
        if not changed:
            break
    assert not w
    filled = Counter()
    for plaquette in area:
        filled.update(boundary(plaquette, n))
    assert {e: c for e, c in before.items() if c} == {e: c for e, c in filled.items() if c}
    return len(area)


def replay(n):
    cycles = [tuple([mu+1]*n) for mu in range(4)]
    tree, seam, remaining = 0, 0, 0
    word_checks, area = 0, 0
    for x in product(range(n), repeat=4):
        for mu in range(4):
            y = move(x, mu+1, n)
            internal = x[mu] < n-1
            on_tree = internal and all(x[k] == 0 for k in range(mu+1, 4))
            marked = not internal and all(x[k] == 0 for k in range(4) if k != mu)
            tree += on_tree
            seam += marked
            remaining += not (on_tree or marked)
            w = root_path(x) + (mu+1,) + inverse(root_path(y))
            if not internal:
                w += inverse(cycles[mu])
            area += fill(w, n)
            word_checks += 1
    assert (tree, seam, remaining) == (n**4-1, 4, 3*n**4-3)
    for mu, nu in combinations(range(4), 2):
        u, v = cycles[mu], cycles[nu]
        assert fill(u+v+inverse(u)+inverse(v), n) == n*n
    return word_checks, area


if __name__ == "__main__":
    print("PASS: physical rooted positive-link Haar coordinates and signed fundamental "
          "square swaps on the 3^4 and 4^4 tori:", replay(3), replay(4))

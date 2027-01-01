"""Finite checks of the length-three Koszul obstruction. Research for #305."""
from itertools import combinations, permutations, product

AXES = range(4)
V = list(combinations(AXES, 1))
W = list(combinations(AXES, 2))


def sign(indices):
    return (-1) ** sum(x > y for x, y in combinations(indices, 2))


def multiply(state, i):
    """Sum of the three coordinates, exterior multiplication truncated at two."""
    for j, slot in enumerate(state):
        if len(slot) == 1 and i not in slot:
            pair = (i,) + slot
            out = state[:j] + (tuple(sorted(pair)),) + state[j+1:]
            yield out, sign(pair)


def rank(states):
    # Full rank over one prime guarantees full rank over Q here.
    prime = 1009
    pivots = {}
    for state in states:
        col = {}
        for i in AXES:
            for out, s in multiply(state, i):
                k = i, out
                col[k] = (col.get(k, 0) + s) % prime
        while col:
            k = min(col)
            if k not in pivots:
                inv = pow(col[k], -1, prime)
                pivots[k] = {t: v*inv % prime for t, v in col.items()}
                break
            scalar = col[k]
            for t, v in pivots[k].items():
                val = (col.get(t, 0) - scalar*v) % prime
                if val:
                    col[t] = val
                else:
                    col.pop(t, None)
    return len(pivots)


def dimensions():
    # Reynolds traces for the full tensor cube and the flip on the invariant part.
    tr = tr_swap = size = 0
    for perm in permutations(AXES):
        for diag in product((-1, 1), repeat=4):
            if sign(perm)*diag[0]*diag[1]*diag[2]*diag[3] != 1:
                continue
            size += 1
            action = {}
            for i, j in W:
                pair = (perm[i], perm[j])
                action[i, j] = tuple(sorted(pair)), sign(pair)*diag[i]*diag[j]
            for a, b, c in product(W, repeat=3):
                (x, u), (y, v), (z, w) = action[a], action[b], action[c]
                if (x, y, z) == (a, b, c):
                    tr += u*v*w
                if (y, x, z) == (a, b, c):
                    tr_swap += u*v*w
    assert size == 192 and tr % size == tr_swap % size == 0
    return tr//size, tr_swap//size


def main():
    states = [a for a in product(V+W, repeat=3) if sum(map(len, a)) == 4]
    assert rank(states) == len(states) == 288
    assert dimensions() == (2, -2)
    # Two supercurrent factors are trivial for coordinate multiplication.
    assert rank([((), (), v) for v in V]) == 4
    assert rank([((), (), w) for w in W]) == 0
    print("JJT kernel only at q=1; TTT q=1 rank 288; q=3 invariants 0 symmetric, 2 alternating")


if __name__ == "__main__":
    main()

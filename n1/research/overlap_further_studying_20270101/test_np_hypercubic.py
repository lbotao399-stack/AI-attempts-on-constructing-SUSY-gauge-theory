"""Integer character computation for the cubic in a Ward reading on the AP torus."""
from itertools import permutations, product


def sign(p):
    return (-1)**sum(i > j for a, i in enumerate(p) for j in p[a+1:])


# Self-dual and anti-self-dual two-form bases with first component 0i.
def bivector(i, hand):
    j, k = sorted(set((1, 2, 3))-{i})
    return {(0, i): 1, (j, k): hand*sign((i, j, k))}


def action(p, s, hand):
    rows = []
    for i in (1, 2, 3):
        v = {}
        for (a, b), c in bivector(i, hand).items():
            x, y = p[a], p[b]
            v[min(x, y), max(x, y)] = c*s[a]*s[b]*sign((x, y))
        row = [v.get((0, k), 0) for k in (1, 2, 3)]
        assert sum(x*x for x in row) == 1
        k = next(k for k in (1, 2, 3) if row[k-1])
        assert v == {a: b*row[k-1] for a, b in bivector(k, hand).items()}
        rows.append(row)
    return rows


def chars(p, s, hand):
    r = action(p, s, hand)
    u = sum(r[i][i] for i in range(3))
    square = sum(r[i][j]*r[j][i] for i, j in product(range(3), repeat=2))
    assert (u*u + square) % 2 == 0
    return u, (u*u + square)//2-1


def check():
    for hand in (1, -1):
        n = cubic = profile = 0
        for p in permutations(range(4)):
            for s in product((1, -1), repeat=4):
                if sign(p)*s[0]*s[1]*s[2]*s[3] != 1:
                    continue
                n += 1
                u, _ = chars(p, s, hand)
                v, V = chars(p, s, -hand)
                cubic += (1+u)*v*(1+v)
                profile += (1+u)*(v+V)
        assert (n, cubic, profile) == (192, 192, 0)
        print("spin sign", hand, "proper actions", n, "cubic", cubic//n,
              "profile derivative", profile//n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()

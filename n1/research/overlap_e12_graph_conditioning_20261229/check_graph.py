"""Check finite-group changes of variables, including a common endpoint."""
from itertools import permutations, product


G = tuple(permutations(range(3)))
one = G[0]


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(3))


def sign(a):
    return (-1) ** sum(a[i] > a[j] for i in range(3) for j in range(i+1, 3))


def standard(a):
    return sum(i == v for i, v in enumerate(a))-1


# The constant and the 2-dimensional standard block. Excludes the sign.
def kernel(a):
    return 1+2*standard(a)


def check(ok):
    if not ok:
        raise AssertionError


def orbit():
    check(any(mul(x, y) != mul(y, x) for x, y in product(G, repeat=2)))
    count = 0
    for a, b in product(G, repeat=2):
        check(sum(kernel(g)*standard(mul(a, mul(g, b))) for g in G)
              == len(G)*standard(mul(a, b)))
        check(sum(kernel(g)*sign(mul(a, mul(g, b))) for g in G) == 0)
        check(sum(kernel(mul(a, inv(g)))*kernel(mul(g, inv(b))) for g in G)
              == len(G)*kernel(mul(a, inv(b))))
        count += 3
    return count


def change():
    # g,h act at opposite ends of w and each acts freely at one short end.
    # z and t are old short products. No independent copies for a reversal.
    def index(q):
        return G.index(q)

    def long(w):
        return 5*standard(w) + 3*sign(w) - index(w)

    def joint(z, t, a):
        return (index(z)-1)*(index(t)-3)+a*(index(mul(t, z))-2)

    def point(w, z, t):
        return (w, z, t, inv(w), mul(inv(t), mul(w, z)))

    total = {}
    for w, z, t, g, h in product(G, repeat=5):
        new = point(mul(g, mul(w, inv(h))), mul(g, z), mul(t, inv(h)))
        for a in (1, -1):
            k = new, a
            total[k] = total.get(k, 0)+kernel(g)*kernel(h)*long(w)*joint(z, t, a)
    wrong = 0
    for (obs, a), answer in total.items():
        w, z1, t1, rev, crossed = obs
        check(mul(w, rev) == one and crossed == mul(mul(inv(t1), w), z1))
        expected = separated = 0
        for z, t in product(G, repeat=2):
            g, h = mul(z1, inv(z)), mul(inv(t1), t)
            w0 = mul(inv(g), mul(w, h))
            wt = kernel(g)*kernel(h)*joint(z, t, a)
            expected += wt*long(w0)
            separated += wt*long(w)
        check(answer == expected)
        wrong += answer != separated
    check(len(total) == 2*len(G)**3 and wrong > 0)
    return len(total), wrong


def prefixes():
    # Apply a word of left multipliers through different oriented letters.
    # Pullback of X_k ... X_1 on functions means X_1 moves the group last.
    count = 0
    wrong = 0
    for w, z, x, y, a, b in product(G, repeat=6):
        u = inv(w)
        # Prefix a is used for u, and a*u*b is used for z.
        p = mul(a, mul(u, b))
        start = mul(p, z)
        r = mul(inv(p), mul(y, p))
        q = mul(inv(a), mul(x, a))
        w1 = mul(w, inv(q))
        z1 = mul(r, z)
        got = mul(a, mul(inv(w1), mul(b, z1)))
        check(got == mul(x, mul(y, start)))
        wrong += got != mul(y, mul(x, start))
        count += 1
    check(wrong > 0)
    return count, wrong


if __name__ == "__main__":
    gates = orbit()
    joint, separated = change()
    tests, reversed_order = prefixes()
    print(f"PASS {gates} orbit checks, {joint} density entries, {tests} ordered moves,"
          f" {separated} detached and {reversed_order} reverse-order discrepancies")

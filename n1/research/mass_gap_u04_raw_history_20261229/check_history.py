"""Exact chronological finite-group and hidden-record controls.

The finite grid checks algebra, not approximation of SU(2) by a grid.
The repair colour law is evaluated with its original four colours.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import factorial, prod

count = 0


def check(ok, case):
    global count
    if not ok:
        raise ArithmeticError(case)
    count += 1


def push(law, p):
    out = defaultdict(Q)
    for x, w in law.items():
        out[p(x)] += w
    return dict(out)


def read(law, f):
    return sum(w * f(x) for x, w in law.items())


def difference(a, b):
    return sum(abs(a.get(x, 0) - b.get(x, 0)) for x in a.keys() | b.keys())


def normalized(law):
    z = sum(law.values())
    return {x: Q(w, z) for x, w in law.items()}


def append(law, kernel):
    return {(x, y): a*b for x, a in law.items() for y, b in kernel(x).items() if a*b}


def pair(law, other):
    return append(law, lambda _: other)


def unit(law, case):
    check(sum(law.values()) == 1 and min(law.values()) >= 0, case)


def proper(q):
    return len(q) >= 2 and all(c != q[i-1] for i, c in enumerate(q))


@cache
def deletion(q):
    if not proper(q):
        return 0
    if len(q) == 2:
        return 2
    return sum(deletion(q[:i] + q[i+1:]) for i in range(len(q)))


def insertion(n):
    weights = {q: 2 for q in permutations(range(4), 2)}
    for size in range(3, n+1):
        nxt = defaultdict(int)
        for word, w in weights.items():
            for i in range(size):
                for c in range(4):
                    if c not in (word[i-1], word[i % len(word)]):
                        nxt[word[:i] + (c,) + word[i:]] += w
        weights = nxt
    return weights


def repair():
    for n in range(2, 8):
        weights = insertion(n)
        check(sum(weights.values()) == 3 * 2**n * factorial(n), ("cycle", n))
        for q in product(range(4), repeat=n):
            check(deletion(q) == weights.get(q, 0), ("insertion", n, q))
            check(deletion(q) == deletion(q[1:] + q[:1]) == deletion(q[::-1]), ("orientation", q))
    # A proper word need not have any admissible deletion.
    check(proper((0, 1, 0, 1)) and not deletion((0, 1, 0, 1)), "alternating")
    qlaw = normalized(insertion(5))
    check(len(set(qlaw.values())) > 1, "nonuniform positive weights")
    unit(qlaw, "colours")
    # Only the order of the two independent continuous priorities is read.
    # One frame at each actual site is shared by the two adjacent edges.
    colour = push(qlaw, lambda q: (q[0], int(q[1] == q[4])))
    marks = {z: Q(1, 9) for z in product(range(3), repeat=2)}
    frames = {z: Q(1, 16) for z in product(range(4), repeat=2)}
    order = {z: Q(1, 2) for z in permutations(range(2))}
    expanded = pair(colour, pair(marks, pair(frames, order)))
    unit(expanded, "repair")
    for pick, target in [(lambda z: z[0], colour), (lambda z: z[1][0], marks),
                         (lambda z: z[1][1][0], frames), (lambda z: z[1][1][1], order)]:
        check(push(expanded, pick) == target, "repair marginal")

    def ticket(z):
        ((c, b), (m, (f, t))) = z
        i, j = t
        # The two routed reads share the physical frame at the middle site.
        a = (f[i]-f[j]+m[j]+c) % 4
        d = (f[j]-f[i]+2*m[i]+b) % 4
        return a, d

    summary = push(expanded, ticket)
    unit(summary, "repair ticket")
    check(read(expanded, lambda z: int(sum(ticket(z)) % 4 ==
              (z[0][0]+z[0][1]+z[1][0][z[1][1][1][1]]+2*z[1][0][z[1][1][1][0]]) % 4)) == 1,
          "middle frame cancellation")
    check(read(frames, lambda z: int(z[0] == z[1])) == Q(1, 4), "redraw control")
    return summary


bits = tuple(product(range(2), repeat=2))
sites = [(v, h) for v in range(3) for h in range(2)]


def bit(t, k):
    return t if k else 1-t


def roster(s):
    v, hidden = s
    w = hidden if v == 2 else 0
    for i, j, t in product(bits, bits, range(2)):
        α = prod(bit(Q((1+r+2*v+w) % 5, 4), i[r]) for r in range(2))
        β = prod(bit(Q((1+i[r]+2*i[1-r]+r+v+w) % 6, 5), j[r]) for r in range(2))
        γ = bit(Q((sum(i)+3*j[0]+2*j[1]+v+w) % 7, 6), t)
        price = α * β * γ
        # Distinct predictions on null tags do not affect the law.
        yield (i, j, t), price, tuple(
            (i[e] + 2*j[1-e] + t + v + w + (hidden if price == 0 else 0)) % 4
            for e in range(2))


# C4 inside SU(2), with diagonal entries i^d and i^(-d). At y = log 2,
# exp(-y(1-Re tr(U)/2)) has values 1, 1/2, 1/4, 1/2.
group = tuple(product(range(4), repeat=2))
noise = (Q(4, 9), Q(2, 9), Q(1, 9), Q(2, 9))


@cache
def raw(s):
    by_density, by_innovation = {}, {}
    tags = {r: w for r, w, q in roster(s) if w}
    unit(tags, ("tag", s))
    for r, w, q in roster(s):
        if w:
            for u in group:
                by_density[r, u] = w * prod(noise[(a-b) % 4] for a, b in zip(u, q))
                v = tuple((a+b) % 4 for a, b in zip(u, q))
                by_innovation[r, v] = w * prod(noise[a] for a in u)
    check(by_density == by_innovation, ("Haar substitution", s))
    check(push(by_density, lambda z: z[0]) == tags, ("tag marginal", s))
    unit(by_density, ("row", s))
    return by_density


def complete(aux):
    for s in sites:
        for k in range(4):
            # A signed word on the joint sample, with incident endpoint cancellation.
            def index(r, u):
                i, j, t = r
                return (u[0]-u[1]+i[0]+j[1]+2*t+k*s[0]+s[1]) % 4

            def signed(x, z):
                c, d = z
                a = index(*x)
                return (1, 0, -1, 0)[(a + c + d + k) % 4] + int(c == a) - int(d == k)

            @cache
            def continuation(a):
                return read(aux, lambda z: (1, 0, -1, 0)[(a+z[0]+z[1]+k) % 4]
                            + int(z[0] == a) - int(z[1] == k))

            first = read(push(raw(s), lambda x: index(*x)), continuation)
            second = sum(w * sum(prod(noise[(a-b) % 4] for a, b in zip(u, q))
                                 * continuation(index(r, u)) for u in group)
                         for r, w, q in roster(s) if w)
            # Regroup independently by the repair sample.
            third = sum(w * read(raw(s), lambda x: signed(x, z)) for z, w in aux.items())
            check(first == second == third, ("signed chronology", s, k))
    # A single centred sign read twice is not two independent reads.
    sign = lambda u: (-1)**u[0]
    base = {u: Q(1, len(group)) for u in group}
    check(read(base, lambda u: sign(u)**2) == 1 and read(base, sign)**2 == 0, "shared sign")


def compare():
    for v in range(2):
        A, B = [list(roster((v, h))) for h in range(2)]
        check(any(a[2] != b[2] for a, b in zip(A, B) if not a[1]), ("null prediction", v))
        check(raw((v, 0)) == raw((v, 1)), ("factor", v))
    check(raw((2, 0)) != raw((2, 1)), "bad flag is active")

    def record(z):
        s, draw = z
        return s[0], draw

    for trial in range(16):
        h = lambda s, j: ((7*trial + 2*s[0] + (j+1)*s[1] + 3*j) % 11)
        left, right = [{s: Q(h(s, j), 23+j) for s in sites} for j in range(2)]
        if trial % 2:
            left, right = map(normalized, (left, right))
        a, b = (push(law, lambda s: s[0]) for law in (left, right))
        L, R = (append(law, raw) for law in (left, right))
        for original, full in ((left, L), (right, R)):
            check(push(full, lambda z: z[0]) == {s: w for s, w in original.items() if w},
                  ("full prefix", trial))
        check(difference(L, R) == difference(left, right), ("no strict contraction", trial))
        A, B = push(L, record), push(R, record)
        err = difference(a, b)
        check(difference(A, B) <= err + 2 * min(a[2], b[2]), ("one-sided flag", trial))
        # Append a second read of the recorded raw symbol, then forget all earlier data.
        nxt = lambda z: {(z[0]+sum(z[1][1])+d) % 4: w for d, w in enumerate(noise)}
        C, D = (push(append(law, nxt), lambda z: z[1]) for law in (A, B))
        check(difference(C, D) <= difference(A, B), ("suffix", trial))
        for mask in product(range(2), repeat=4):
            d = read(C, lambda z: mask[z]) - read(D, lambda z: mask[z])
            total = sum(C.values()) - sum(D.values())
            check(abs(2*d-total) <= difference(A, B), ("event and total", trial, mask))
        # Exact growth of the required constant and optimal test on the reduced space.
        f = lambda z: (A.get(z, 0) > B.get(z, 0)) - (A.get(z, 0) < B.get(z, 0))
        g = {s: read(raw(s), lambda w: f((s[0], w))) for s in sites}
        avg = sum(left[2, j]*g[2, j] for j in range(2)) / a[2] if a[2] else 0
        z = {0: g[0, 0], 1: g[1, 0], 2: avg}
        check(read(left, g.get) == read(a, z.get) and abs(avg) <= 1, ("extension", trial))
        check(abs(read(right, g.get)-read(b, z.get)) <= 2*b[2], ("average charge", trial))
        check(read(A, f)-read(B, f) == difference(A, B), ("sign", trial))
    # A later observation recovers one hidden bit only on a flag of arbitrary mass.
    for n in range(1, 17):
        t = Q(1, n)
        l, r = ({(0, 0): 1-t, (1, j): t} for j in range(2))
        check(push(l, lambda s: s[0]) == push(r, lambda s: s[0]), ("discard", t))
        check(difference(l, r) == 2*t and read(r, lambda s: s[1]) == t, ("sharp", t))


if __name__ == "__main__":
    complete(repair())
    compare()
    print("PASS", count, "exact chronology, normalization, signed and flag checks")

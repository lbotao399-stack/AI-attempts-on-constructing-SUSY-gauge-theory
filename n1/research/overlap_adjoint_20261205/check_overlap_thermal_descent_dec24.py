"""Finite controls for the physical-mass reduction of Issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026.
These identities test the stated examples, not the uniform estimates.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

checks = Counter()
rng = Random(3052412)


def verify(test, valid):
    if not valid:
        raise AssertionError((test, checks[test]))
    checks[test] += 1


def mat(n, m):
    return [[Q(rng.randrange(-4, 5)) for _ in range(m)] for _ in range(n)]


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return list(map(list, zip(*a)))


def scale(c, a):
    return [[c*x for x in row] for row in a]


def add(a, b, c=1):
    assert len(a) == len(b) and all(len(x) == len(y) for x, y in zip(a, b))
    return [[u+c*v for u, v in zip(x, y)] for x, y in zip(a, b)]


def mult(a, *args):
    for b in args:
        assert len(a[0]) == len(b)
        a = [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]
    return a


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def block(a, b, c, d):
    return [x+y for x, y in zip(a, b)]+[x+y for x, y in zip(c, d)]


def eliminate(a):
    n = len(a)
    p = [x+y for x, y in zip(a, eye(n))]
    det = Q(1)
    for j in range(n):
        i = next((i for i in range(j, n) if p[i][j]), None)
        if i is None:
            return Q(), None
        if i != j:
            det = -det
            p[i], p[j] = p[j], p[i]
        z = p[j][j]
        det *= z
        p[j] = [x/z for x in p[j]]
        for i in range(n):
            if i != j:
                p[i] = [x-p[i][j]*y for x, y in zip(p[i], p[j])]
    return det, [x[n:] for x in p]


def det(a):
    return eliminate(a)[0]


def inv(a):
    d, b = eliminate(a)
    assert d
    return b


for n in range(2, 7):
    for j in range(1, n+1):
        x = mat(n, n)
        x[0] = [Q()]*n  # exact zero before the mass shift
        a = add(mult(transpose(x), x), eye(n), Q(1, 121))
        m = sub(a, range(j), range(j))
        s = [[v*3**i for v in row] for i, row in enumerate(eye(j))]
        y = mult(s, m, inv(s))
        for w in (Q(1, 4), Q(1, 7)):
            def split(k):
                b = inv(add(k, eye(j), w))
                f = scale(w**3, mult(b, b, b))
                g = add(eye(j), f, -1)
                top = add(add(b, mult(b, b), w), mult(b, b, b), w*w)
                verify("weighted split", mult(inv(g), top) == inv(k))
                return g
            g0, g1 = split(m), split(y)
            verify("similarity", det(g0) == det(g1) > 0)
            verify("ordered inverse", mult(s, g0, inv(s)) == g1)


# The two exterior blocks communicate only through the middle block.
# Vary the inner dimension independently of both exterior dimensions.
for r in range(1, 5):
    for n, k in ((4, 5), (3, 2), (2, 4)):
        p, q = mat(n, r), mat(k, r)
        z = mat(r, r)
        b = add(eye(r), mult(z, transpose(z)))
        c = add(eye(n), mult(p, transpose(p)), 4)
        d = add(eye(k), mult(q, transpose(q)), 4)
        zeros = scale(0, mat(n, k))
        whole = block(block(c, zeros, transpose(zeros), d), p+q, transpose(p+q), b)
        h = mult(p, inv(b))
        f = scale(-1, mult(h, transpose(q)))
        u = add(c, mult(h, transpose(p)), -1)
        v = add(d, mult(q, inv(b), transpose(q)), -1)
        schur = block(u, f, transpose(f), v)
        verify("elimination", det(whole) == det(b)*det(schur) > 0)
        cross = sub(inv(whole), range(n), range(n, n+k))
        verify("inverse transmission", cross == scale(-1, mult(
            inv(u), f, inv(add(v, mult(transpose(f), inv(u), f), -1)))))
        a1 = mult(transpose(h), inv(u), h)
        a2 = mult(transpose(q), inv(v), q)
        terms = [(-1)**l*det(sub(a1, i, j))*det(sub(a2, j, i))
                 for l in range(r+1)
                 for i in combinations(range(r), l)
                 for j in combinations(range(r), l)]
        verify("minor count", len(terms) == comb(2*r, r) <= 4**r)
        verify("separated determinant", det(schur) == det(u)*det(v)*sum(terms))
        verify("empty coupling", det(block(u, zeros, transpose(zeros), v)) == det(u)*det(v))


# Entropy multiplied by total mass, then exponentiated, is rational.
# Division corresponds to subtraction before exponentiating.
def entropy(counts, *fields):
    z = sum(counts.values())
    joint = Counter()
    for word, weight in counts.items():
        joint[tuple(word[i] for i in fields)] += weight
    return Q(z**z, prod(x**x for x in joint.values()))


def information(counts, a, b, w=()):
    return (entropy(counts, *w, *a)*entropy(counts, *w, *b)
            / entropy(counts, *w)/entropy(counts, *w, *a, *b))


# Noncommuting products test only the entropy identity, not connectedness.
group = list(permutations(range(3)))
for g in group:
    law = {(x, y, tuple(x[g[i]] for i in y)): rng.randrange(1, 6)
           for x in group for y in group}
    joint = entropy(law, 0, 1)
    for i, j in combinations(range(3), 2):
        verify("rotation entropy", entropy(law, i, j) == joint)
        verify("mutual information",
               entropy(law, i)*entropy(law, j) == joint*information(law, (i,), (j,)))
for count in range(1, 5):
    law = {x: rng.randrange(1, 6) for x in product(range(2), repeat=2*count+1)}
    a, b, w = tuple(range(count)), tuple(range(count, 2*count)), (2*count,)
    total = information(law, a, b, w)
    left = right = full = Q(1)
    for i in range(count):
        past = w+a[:i]+b[:i]
        left *= information(law, (a[i],), (b[i],), past)
        right *= information(law, (a[i],), b, past)
        full *= information(law, (a[i],), b, w+a[:i])
    verify("return exterior", 1 <= left <= right <= full == total)
    e = entropy(law, *w)
    ea, eb, eab = (entropy(law, *w, *u)/e for u in (a, b, a+b))
    verify("conditional split", (eb/eab)*(ea/eab) == total/eab)


# At each selected axial span enumerate actual path bonds, keeping
# track of the ternary place at which each was used. Test both orders
# of the axial and transverse directions, including on wrapping cells.
def runs(origin, offset, n, mu):
    point = list(origin)
    p = n//3
    while p:
        for axis in range(4):
            length = p*(offset[axis]//p % 3)
            if axis == mu:
                yield tuple(point), length, p
            point[axis] += length
        p //= 3


def last(origin, offset, n, h, mu, nu, phase, span, period):
    a = origin[mu] % h//(h//9)*(h//9)
    hits = []
    for point, length, place in runs(origin, offset, n, mu):
        if (point[nu]-phase) % (9*h) < h:
            continue
        for j in range(length):
            t = point[mu]+j
            if (t-a-2*h//3) % h < span:
                hits.append((t, place, tuple(point[i] % period for i in range(4) if i != mu)))
    verify("whole spans", len(hits) % span == 0 and span <= len(hits) <= 8*span)
    for k in range(0, len(hits), span):
        t, place, line = hits[k]
        verify("unbroken rotation", (t-a-2*h//3) % h == 0 and
               hits[k:k+span] == [(t+i, place, line) for i in range(span)])
    t, place, line = hits[-span]
    verify("last place", place == h and all(x[0] < t for x in hits[:-span]))
    verify("transverse residue", tuple(x % h for x in line) ==
           tuple(origin[i] % h for i in range(4) if i != mu))
    target = tuple((x+y) % period for x, y in zip(origin, offset))
    block = list(line)
    block.insert(mu, t % period)
    verify("same small cell", all((i-o) % period//(9*h) == (j-o) % period//(9*h)
                                  for i, j, o in zip(block, target, origin)))
    return t, line


for height in range(1, 5):
    successes = Counter()
    for digits in product(range(27), repeat=height):
        first = next((j for j, x in enumerate(digits)
                      if x//9 != 0 and x//3 % 3 != 0 and x % 3 == 0), height)
        successes[first] += 1
    verify("digit trials", successes[height] == 23**height and all(
        successes[j] == 4*23**j*27**(height-1-j) for j in range(height)))

for mu, nu in permutations(range(4), 2):
    for h, span in ((27, 2), (81, 7)):
        n, period = 27*h, 32*27*h
        for i in range(24):
            origin = tuple(rng.randrange(period) if i % 2 == 0 else
                           period-rng.randrange(1, n//3) for _ in range(4))
            offset = [rng.randrange(n) for _ in range(4)]
            offset[mu] = (offset[mu]//(3*h)*3*h+rng.randrange(1, 3)*h
                          +rng.randrange(h//3))
            offset[nu] = (offset[nu]//(9*h)*9*h+rng.randrange(1, 3)*3*h
                          +rng.randrange(3*h))
            b = origin[nu] % (9*h)//(h//3)*(h//3)
            picks = [last(origin, offset, n, h, mu, nu, b-j, span, period)
                     for j in (0, h//3-1, rng.randrange(h//3))]
            verify("last independent of phase", len(set(picks)) == 1)
            second = list(origin)
            second[nu] = (second[nu]+(1 if origin[nu] % (h//3) == 0 else -1)) % period
            t, line = last(second, offset, n, h, mu, nu, b, span, period)
            verify("distinct lines", line != picks[0][1])


# Verify the pinching as an average, including non-orthogonal columns.
for n in range(2, 8):
    x = mat(5, n)
    g = mult(transpose(x), x)
    for k in range(1, min(n, 4)+1):
        pinched = [[u*int(i % k == j % k) for j, u in enumerate(row)]
                   for i, row in enumerate(g)]
        avg = scale(0, g)
        for signs in product((-1, 1), repeat=k):
            avg = add(avg, [[u*signs[i % k]*signs[j % k] for j, u in enumerate(row)]
                            for i, row in enumerate(g)])
        verify("sign pinching", avg == scale(2**k, pinched))
        for v in (mat(n, 1) for _ in range(4)):
            diff = add(scale(k, pinched), g, -1)
            verify("reverse bound", mult(transpose(v), diff, v)[0][0] >= 0)


for n in (81, 243, 729):
    period = 96*n
    for length in range(2, n//5):
        for d in (1, length-1):
            for shift in (0, length-1):
                for begin in (0, n):
                    verify("common cut", -period//2+d <= -n+shift <= -4*length-1+shift
                           < -2*length < -2*length+d <= begin+shift
                           < begin+shift+n <= period//2)
    for j in range(1, 8):
        q, q0 = [max(3**u for u in range(8) if 3**(8*u) <= n**k) for k in (j, j-1)]
        verify("four residues", q % q0 == 0 and q**8 <= 3**8*n*q0**8)
        if j == 7:
            verify("last row count", n**7 <= (3*q)**8)

verify("count log", -Q(5, 2)+Q(3, 4) == -Q(7, 4))
verify("buffer rank", Q(23, 16)-1-Q(7, 4) == -Q(21, 16))
verify("summed costs", max(1-Q(21, 16), -Q(1, 4), -Q(1, 2)) < -Q(1, 5))
verify("digit fraction", Q(23, 27)**60*3**8 < 1)  # e < 3
verify("height bound", 27**60 < Q(8, 3)**205)  # 8/3 < e
verify("split cost", 4*205 == 820 and (820+4)//2-10000//4 <= -8)
verify("small width", (1-Q(5, 4))/2 == -Q(1, 8))

for name, count in sorted(checks.items()):
    print(name, count)
print("PASS", sum(checks.values()), "exact checks")

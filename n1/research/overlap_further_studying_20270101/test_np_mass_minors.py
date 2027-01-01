"""Undivided single-Majorana tests by enumeration of complex slot sets."""
from fractions import Fraction as Q
from itertools import combinations


def determinant(rows):
    a = [r.copy() for r in rows]
    result = Q(1)
    for i in range(len(a)):
        k = next((j for j in range(i, len(a)) if a[j][i]), None)
        if k is None:
            return Q(0)
        if k != i:
            a[k], a[i] = a[i], a[k]
            result = -result
        result *= a[i][i]
        for j in range(i+1, len(a)):
            d = a[j][i]/a[i][i]
            if d:
                for t in range(i+1, len(a)):
                    a[j][t] -= d*a[i][t]
    return result


def frame(n, occupied, pairs):
    a = [
        [Q(i == j) for s in occupied for j in (2*s, 2*s+1)] for i in range(2*n)]
    c, s = Q(3, 5), Q(4, 5)
    for x, y, twist in pairs:
        for b in (0, 1):
            i, j = 2*x+b, 2*y+(b ^ twist)
            t = -s if b and twist else s
            a[i], a[j] = ([c*u-t*v for u, v in zip(a[i], a[j])],
                          [t*u+c*v for u, v in zip(a[i], a[j])])
    for i in range(2*len(occupied)):
        for j in range(2*len(occupied)):
            assert sum(r[i]*r[j] for r in a) == (i == j)
    return a


def sample(p, a):
    n, m = len(a)//2, len(a[0])//2
    z = [Q(0)]*(n+1)
    norms = [Q(0)]*(n+1)
    for lines in combinations(range(n), m):
        minor = determinant([a[i] for j in lines for i in (2*j, 2*j+1)])
        assert minor >= 0
        z[len(set(range(p)) ^ set(lines))] += minor
    assert sum(z) == 1
    for sites in combinations(range(2*n), 2*m):
        minor = determinant([a[i] for i in sites])
        count = len(set(range(2*p)) ^ set(sites))
        assert count % 2 == 0
        norms[count//2] += minor**2
    assert sum(norms) == 1
    for k, x in enumerate(norms):
        at = lambda i: z[i] if 0 <= i <= n else 0
        assert x == sum(value*at(2*k-i) for i, value in enumerate(z))
        d = (k-p+m) % 2
        mid = at(k-d)*at(k+d)
        assert (1+d)*mid <= x <= (k+1)*mid
        assert at(k)**2 >= at(k-2)*at(k+2)
    return z


def check():
    cases = 0
    for n in (2, 3, 4, 5):
        moves = [(j, (j+1) % n, j % 2) for j in range(n)]
        for m in range(n+1):
            a = frame(n, list(range(m)), moves)
            for p in range(n+1):
                sample(p, a)
                cases += 1
    # Unmixed holes and particles in both chiralities, plus one tilted line.
    for occupied in ([0, 3], [0, 3, 4], [0, 2, 3], [0, 1, 2]):
        a = frame(5, occupied, [(0, 4, 1)])
        z = sample(2, a)
        e = len(set(occupied) ^ {0, 1})
        assert z[e] == (1 if 4 in occupied else Q(9, 25))
        cases += 1
    print(f"Mass coefficient convolution and central bounds passed on {cases} frames")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()

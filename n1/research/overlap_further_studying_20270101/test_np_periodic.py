"""Untwisted periodic link patch. Exact spin identities and floating mode checks."""
from cmath import exp
from itertools import product
from math import cos, pi, sin, sqrt


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(a, b, scale=1):
    return [[x+scale*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def mul(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, c)) for c in columns] for r in a]


def tensor(a, b):
    return [[x*y for x in r for y in s] for r in a for s in b]


def adj(a):
    return [[x.conjugate() for x in c] for c in zip(*a)]


def scale(a, x):
    return [[x*y for y in row] for row in a]


def norm(a):
    return max(sum(abs(x) for x in r) for r in a)


def positive(a):
    # Hermitian Schur test. Used only as a finite floating regression.
    for _ in range(len(a)):
        d = a[0][0]
        if abs(d.imag) > 1e-10 or d.real < 1e-12:
            return False
        a = [[a[i][j]-a[i][0]*a[0][j]/d for j in range(1, len(a))]
             for i in range(1, len(a))]
    return True


x = [[0, 1], [1, 0]]
y = [[0, -1j], [1j, 0]]
z = [[1, 0], [0, -1]]
pauli = [x, y, z]
gamma = [tensor(y, s) for s in pauli] + [tensor(x, eye(2))]
spin = []
for i in range(3):
    l = [[0]*3 for _ in range(3)]
    j, k = (i+1) % 3, (i+2) % 3
    l[j][k], l[k][j] = -1j, 1j
    spin.append(l)


def check_spin():
    a = [[0]*6 for _ in range(6)]
    for s, l in zip(pauli, spin):
        assert mul(mul(l, l), l) == l
        a = add(a, tensor(s, l))
    assert a == adj(a)
    assert sum(a[i][i] for i in range(6)) == 0
    assert add(mul(a, a), a) == scale(eye(6), 2)
    for i, j in product(range(4), repeat=2):
        assert add(mul(gamma[i], gamma[j]), mul(gamma[j], gamma[i])) == (
            scale(eye(4), 2*(i == j)))


def wilson(p, angle):
    u = [add(add(eye(3), l, -1j*sin(angle)), mul(l, l), cos(angle)-1)
         for l in spin]+[eye(3)]
    w = scale(eye(12), 3)
    for t, g, a in zip(p, gamma, u):
        hop = scale(a, exp(1j*t))
        w = add(w, tensor(add(eye(4), g, -1), hop), -0.5)
        w = add(w, tensor(add(eye(4), g), adj(hop)), -0.5)
    return w


def overlap(w):
    # Newton polar iteration with a scalar starting normalization.
    a = scale(w, 1/8)
    for _ in range(22):
        err = add(eye(12), mul(adj(a), a), -1)
        if norm(err) < 2e-14:
            return scale(add(eye(12), a), 0.5)
        a = add(a, mul(a, err), 0.5)
    raise AssertionError("polar iteration did not converge")


def run():
    check_spin()
    count = 0
    for n in (2, 3, 6, 11, 37):
        angle = 1/(4*n)
        momenta = [(0, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 0),
                   (1, 1, n-1, 0), (n//2,)*4, (0, 1, n//2, n-1)]
        for indices in momenta:
            p = [2*pi*i/n for i in indices]
            d = overlap(wilson(p, angle))
            gram = mul(adj(d), d)
            assert positive(add(gram, eye(12), -(angle/4)**2))
            if not any(indices):
                scalar = 1-2*cos(angle)
                vals = [(1+scalar/sqrt(scalar**2+k*k*sin(angle)**2))/2
                        for k in (1, 2)]
                assert abs(sum(gram[i][i] for i in range(12))
                           -8*vals[0]-4*vals[1]) < 1e-12
                assert norm(mul(*(add(gram, eye(12), -v) for v in vals))) < 1e-12
                assert norm(overlap(wilson(p, 0))) < 1e-12
            count += 1
    print("Periodic spin identities and", count, "bare Wilson polar blocks passed")


if __name__ == "__main__":
    run()

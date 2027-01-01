"""Exact finite tests of the harmonic and matching formulas."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def fejer(m, d):
    # Sparse Fourier representation in labelled slots.
    zero = (0,)*d
    spectrum = {zero: Q(1)}
    for i, j in combinations(range(d), 2):
        out = {}
        for v, x in spectrum.items():
            for k in range(1-m, m):
                w = list(v)
                w[i] += k
                w[j] -= k
                w = tuple(w)
                weight = int(k == 0) - Q(m-abs(k), m*m)
                out[w] = out.get(w, 0) + x*weight
        spectrum = {v: x for v, x in out.items() if x}
    assert all(sum(v) == 0 and max(map(abs, v)) <= (m-1)*(d-1) for v in spectrum)
    assert sum(map(abs, spectrum.values())) <= 2**comb(d, 2)
    assert 0 <= 1-spectrum[zero] <= Q(comb(d, 2), m)
    # On each diagonal frequencies fuse, with every coefficient cancelling.
    for i, j in combinations(range(d), 2):
        out = {}
        for v, x in spectrum.items():
            w = list(v)
            w[i] += w[j]
            w[j] = 0
            out[tuple(w)] = out.get(tuple(w), 0) + x
        assert not any(out.values())


def shapes():
    # Four site POVM on a real subspace of a quaternionic two-plane.
    def det(a):
        x, y, z = a
        return x*z-y*y
    def mixed(a, b):
        return (det(tuple(x+y for x, y in zip(a, b)))-det(a)-det(b))/2
    for t in (Q(0), Q(1, 5), Q(1, 2), Q(1)):
        marks = [(t, 0, 0), (0, 0, t), ((1-t)/2, (1-t)/2, (1-t)/2),
                 ((1-t)/2, -(1-t)/2, (1-t)/2)]
        weights = {(i, j): mixed(marks[i], marks[j]) for i, j in product(range(4), repeat=2)}
        assert min(weights.values()) >= 0 and sum(weights.values()) == 1
        for freq in (1, 2, 3):
            def modes(sign):
                return [sign[(i*freq) % 4] for i in range(4)]
            u, v = modes([1, 0, -1, 0]), modes([0, 1, 0, -1])
            def compressed(f):
                return [sum(x*y for x, y in zip(f, col)) for col in zip(*marks)]
            h = sum(w*(1-u[i]*u[j]-v[i]*v[j]) for (i, j), w in weights.items())
            assert h == 1-det(compressed(u))-det(compressed(v))
            assert 0 <= h <= 2


def scale():
    for xi, lam in product((Q(1, 13), Q(21), Q(0)), (Q(0), Q(1, 71), Q(10**60))):
        def mult(k, j):
            return Q(factorial(2*k), factorial(2*j)*2**(k-j)*factorial(k-j))
        def moment(k):
            return sum(mult(k, j)*xi**j*lam**(k-j) for j in range(k+1))
        a, b, side, vac = Q(1, 83), Q(209), Q(29), Q(7, 3)
        zsq = 3*a**2/b**2
        def sector(k):
            return moment(k)*side**(8*k)*vac/(zsq**k*factorial(2*k))
        if moment(1):
            h = 1-lam/moment(1)
            assert 6*a*a*sector(1)*h/(b*b*side**8*vac) == xi
            assert 2*vac*sector(2)/sector(1)**2 == 1-Q(2, 3)*h**2
            for k in range(1, 10):
                assert sector(k)*vac**(k-1)/sector(1)**k == (
                    Q(2**k, factorial(2*k))*sum(
                        mult(k, j)*h**j*(1-h)**(k-j) for j in range(k+1)))


if __name__ == "__main__":
    for m, d in ((2, 2), (7, 2), (3, 4), (4, 4), (2, 6)):
        fejer(m, d)
    shapes()
    scale()
    print("Harmonics: exact Fourier diagonals, two-plane compressions and nine sectors passed")

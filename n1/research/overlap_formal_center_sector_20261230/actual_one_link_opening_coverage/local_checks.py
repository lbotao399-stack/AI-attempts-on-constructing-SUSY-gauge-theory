"""Finite exact checks for Local.md. Python stdlib, no link sampling."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def face_test(n):
    """Verify the six-face argument, also seeing where N=2 fails."""
    def add(x, i):
        return tuple((a + (j == i)) % n for j, a in enumerate(x))

    faces = defaultdict(set)
    for x in product(range(n), repeat=4):
        for i, j in combinations(range(4), 2):
            face = x, i, j
            for link in ((x, i), (add(x, i), j), (add(x, j), i), (x, j)):
                faces[link].add(face)
    assert len(faces) == 4 * n**4
    assert {len(v) for v in faces.values()} == {6}
    link = (0, 0, 0, 0), 0
    maximum = max(len(faces[link] & v) for k, v in faces.items() if k != link)
    assert maximum == (2 if n == 2 else 1)
    return maximum


def shell_test(n):
    grid = range(-n//2, n//2)
    charged = Counter(max(map(abs, x)) for x in product(grid, repeat=4))
    neutral = Counter(max(abs(2*a+1) for a in x) for x in product(grid, repeat=4))
    assert charged.pop(0) == 1
    assert all(c <= 64*j**3+16*j for j, c in charged.items())
    assert all(c == 8*j**3+8*j for j, c in neutral.items())
    assert 2 + sum(F(c, (n*j)**2) for j, c in charged.items()) <= 17
    assert 2 + sum(F(c, (n*j)**2) for j, c in neutral.items()) <= 6


def charged_test():
    # N=4, phase per shifted momentum 2 atan(1/200).
    # The cycle detuning 8 atan(1/200) is below 1/16.
    c, s = F(39999, 40001), F(400, 40001)
    assert c*c + s*s == 1 and F(8, 200) < F(1, 16)
    soft = []
    count = 0
    for sign in (-1, 1):
        cosines = [c, -sign*s, -c, sign*s]
        for k in product(range(4), repeat=4):
            vals = [cosines[i] for i in k]
            b = 3 - sum(vals)
            r2 = b*b + sum(1-u*u for u in vals)
            assert r2 == 1 + 2*sum((1-u)*(1-v) for u, v in combinations(vals, 2))
            if b < 0:
                assert all(b*b <= u*u*r2 and u > 0 for u in vals)
            # Test (1+b/r)/2 < 1/N^2 by exact sign-aware squaring.
            low = b < 0 and b*b > (1 - 2*F(1, 16))**2 * r2
            assert low == (not any(k))
            if low:
                assert b*b < r2
                soft.append((b, r2))
                assert b*b > (1-2*F(1, 40)**2)**2 * r2
            count += 1
    assert len(soft) == 2 and soft[0] == soft[1]
    return count, 4*len(soft)//2


def det(a):
    a = [[F(x) for x in row] for row in a]
    d = F(1)
    for i in range(len(a)):
        p = next((j for j in range(i, len(a)) if a[j][i]), None)
        if p is None:
            return F(0)
        if p != i:
            d = -d
            a[i], a[p] = a[p], a[i]
        d *= a[i][i]
        for j in range(i+1, len(a)):
            f = a[j][i] / a[i][i]
            for k in range(i+1, len(a)):
                a[j][k] -= f*a[i][k]
    return d


def block_test():
    # Eight complex slots and four hard slots. Endpoint hard block can
    # be singular even though the entire endpoint is nonsingular.
    hard = [F(1, 2), F(1, 2), F(1, 3), F(1, 3)]
    h4 = F(1, 6)
    assert prod(hard) == h4**2
    for g in (0, 1, -1):
        a = [[F(0)]*12 for _ in range(12)]
        for i in range(8):
            a[i][i] = F(1, 16)
        for i in range(4):
            a[i+8][i+8] = g * hard[i]
            a[i+8][i], a[i][i+8] = F(1, 8), F(1, 4)
        b = F(1, 9)
        left, right = [3]*8 + [1/x for x in hard], [3]*8 + [1]*4
        scaled = [[left[i]*x*right[j] for j, x in enumerate(row)]
                  for i, row in enumerate(a)]
        assert det(scaled) == det(a)*b**(-8)/h4**2
        assert (det(a) == 0) == (g == 1)  # Schur cancellation at h = 1/2
        if g:
            for i, h in enumerate(hard):
                y = -a[i+8][i]/(g*h)
                assert a[i+8][i]+g*h*y == 0
                assert a[i][i]+a[i][i+8]*y == F(1, 16)-F(1, 32)/(g*h)


def main():
    print("Max shared faces (N=2,4,6)", tuple(face_test(n) for n in (2, 4, 6)))
    for n in range(4, 18, 2):
        shell_test(n)
    print("Shell majorants checked for seven even sides")
    print("N=4 charged blocks and soft skew pairs", charged_test())
    assert 6*(F(1, 120)+4*F(1, 10000))**2 < F(1, 40)**2
    assert 5**2*4**2*2*F(1, 2) == 20**2
    block_test()
    print("Six-link constants and 3 block rescalings passed")


if __name__ == "__main__":
    main()

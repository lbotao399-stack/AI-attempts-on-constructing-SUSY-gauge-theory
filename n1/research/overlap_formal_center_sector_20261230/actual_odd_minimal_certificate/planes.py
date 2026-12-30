"""Exact scalar magnetic Laplacian replay for N=20. Run python3 -I -B planes.py."""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

N, M, HALF = 20, 400, 200
S = 10**28
assert M == N*N == 2*HALF


def signed_clock():
    """Exponents of q = exp(-2*pi*i/400), on the actual forward AP hops."""
    def u(x, y):
        return (HALF - N*y) * (x == N-1)

    def v(x, y):
        return x + HALF * (y == N-1)

    for x in range(N):
        for y in range(N):
            assert (u(x, y) + v((x+1) % N, y) - v(x, y) - u(x, (y+1) % N)) % M == 1
            for cycle, want in [(sum(u(a, y) for a in range(N)), HALF-N*y),
                                (sum(v(x, b) for b in range(N)), HALF+N*x)]:
                assert cycle == want
                assert N*cycle % M == 0
                assert (cycle-HALF) % M != want % M  # dropping one AP sign

    # w_n has support y = row(n) and common magnitude N^(-1/2) on its support.
    def row(n):
        return (N//2-n) % N

    def phase(n, x, y):
        return n*x + HALF*((y+n)//N)

    for n in range(M):
        y = row(n)
        z = row((n+1) % M)
        assert (z+1) % N == y
        for x in range(N):
            assert (u(x, y) + phase(n, (x+1) % N, y) - phase(n, x, y) - n) % M == 0
            assert (v(x, z) + phase(n, x, y) - phase((n+1) % M, x, z)) % M == 0


def pi_bounds():
    """Machin's identity and alternating series, rounded outwards."""
    def atan(d):
        def series(r):
            return sum(F((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(r))
        return series(32), series(33)

    a, b = atan(5)
    c, d = atan(239)
    # (5+i)^4 (239-i) has argument pi/4.
    r, t = 1, 0
    for x, y in [(5, 1)]*4 + [(239, -1)]:
        r, t = x*r-y*t, x*t+y*r
    assert r == t > 0
    low, high = 16*a-4*d, 16*b-4*c
    grid = 10**34
    lo = F(low*grid // 1, grid)
    hi = F(-(-high*grid // 1), grid)
    assert 3 < lo <= low < high <= hi < F(22, 7) and hi-lo <= F(2, grid)
    return lo, hi


def cosines():
    """Integer endpoints over S for cos(2*pi*k/400) with 0 <= k <= 200."""
    lo, hi = pi_bounds()

    def taylor(x, r):
        return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(r+1))

    table = [(S, S)]
    for k in range(1, HALF//2):
        left = taylor(k*hi/HALF, 19)
        right = taylor(k*lo/HALF, 20)
        a, b = left*S // 1, -(-right*S // 1)
        assert 0 < a <= left*S < right*S <= b < S and b-a <= 2
        table.append((a, b))
    table += [(0, 0)] + [(-b, -a) for a, b in reversed(table)]
    assert len(table) == HALF+1
    return table


def reflection():
    """Fold the 400-cycle adjacency by integer reflection orbits.

    In the orthonormal basis the squared hopping is the product of the
    opposite unnormalised adjacency coefficients divided by four.
    """
    for even in [True, False]:
        keys = range(HALF+1) if even else range(1, HALF)
        w = {}
        for n in keys:
            w[n] = {n: 1}
            if n not in (0, HALF):
                w[n][M-n] = 1 if even else -1
        for n in keys:
            adj = {}
            for j, a in w[n].items():
                for dest in ((j-1) % M, (j+1) % M):
                    adj[dest] = adj.get(dest, 0) + a
            wanted = {}
            for j in (n-1, n+1):
                if j in w:
                    coeff = 2 if j in (0, HALF) else 1
                    wanted.update({k: coeff*a for k, a in w[j].items()})
            assert {j: a for j, a in adj.items() if a} == wanted


def count(diag, tick, even):
    """Inertia of the folded tridiagonal at tick/S by scaled leading minors."""
    keys = range(HALF+1) if even else range(1, HALF)
    prev, det, changes = 0, 1, 0
    for k in keys:
        times_four = 2 if even and k in (1, HALF) else 1
        offsq = times_four*(S*S//4)
        prev, det = det, (diag[k]-tick)*det-offsq*prev
        assert det != 0
        changes += (det < 0) != (prev < 0)
    return changes


def bounds_at(table, tick):
    counts = []
    for which in [1, 0]:
        diag = [2*S-ab[which] for ab in table]
        counts.append(tuple(count(diag, tick, even) for even in [True, False]))
    assert counts[0] == counts[1]
    return counts[0]


def main():
    signed_clock()
    reflection()
    print("Signed AP clock and shift checked on all 400 states. Reflection blocks 201+199.")
    table = cosines()
    # Each integer is a lower cut over 10^20. The upper cut is one unit later.
    cuts = (783857043051974991, 2348492913763953376, 3906978373653869037)
    unit = 10**20
    assert S % unit == 0
    for j, low in enumerate(cuts):
        for k, tick in [(j, low), (j+1, low+1)]:
            counts = bounds_at(table, tick*(S//unit))
            assert counts == ((k+1)//2, k//2)
            print(f"cut 0.{tick:020d}  lower and upper counts (even, odd) = {counts}")
    a, b, _ = cuts
    assert 78*unit < a*10000 < (a+1)*10000 < 79*unit
    assert b*1000 > 23*unit
    assert (b-a-1)*1000 > 15*unit
    print(f"Scalar four-axis ground in (0.{2*a:020d}, 0.{2*a+2:020d}), simple")
    print(f"Scalar four-axis second in (0.{a+b:020d}, 0.{a+b+2:020d}), multiplicity two")


if __name__ == "__main__":
    main()

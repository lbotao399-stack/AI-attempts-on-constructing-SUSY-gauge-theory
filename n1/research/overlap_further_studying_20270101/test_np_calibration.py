"""Rational tests of the full history and all tail identities in bare-calibration.md."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import eye, matrix, product, solve


def scaled(a, m):
    return [[a*x for x in row] for row in m]


def check(bare, a, widths, seed, fixed):
    n = len(widths)
    h = [Q(7+seed)]*(n+1)
    collar = Q(2*seed+1, 13)
    beta = [bare+collar-Q(sum(widths[i:]), 9) for i in range(n+1)]
    steps = []
    for j, width in enumerate(widths):
        if not fixed:
            h[j+1] = h[j] * (1+Q((seed+j) % 4, 4))
        d = (beta[j+1]/beta[j]) * (1+Q((-1)**j, 51+seed+j))
        lam = d*(h[j]/h[j+1])**2
        u = Q(1, 21+seed+j)
        l = 3**width
        off = scaled(u, matrix([[1, -1], [-1, 1]]))
        g = [[eye(2)[i][k]-off[i][k] for k in range(2)] for i in range(2)]
        step = scaled(lam/l**3, g)
        steps.append((step, g, l, lam, d))
    assert beta[-1] == bare+collar
    if not fixed:
        assert h[-1] != h[0]
    ref = None
    for i in range(n+1):
        lift, mix = eye(2), eye(2)
        for m, g, l, lam, d in steps[i:]:
            lift = solve(m, lift)
            mix = product(mix, g)
            raw = scaled(l**3/lam, m)
            assert raw == g
            assert product(raw, [[1], [1]]) == [[1], [1]]
        ai = a*prod(3**j for j in widths[i:])
        k = beta[i]/beta[-1] * prod(s[-1] for s in steps[i:])
        unshifted = ai**3 * beta[i]/(h[i]**2*k)
        c = unshifted * (bare/beta[-1])
        assert c != unshifted
        measured = scaled(a**4/h[-1]**2, product(lift, mix))
        assert measured == scaled(c*a/bare, eye(2))
        assert c == ai**3 * bare / (h[-1]**2 * prod(s[-2] for s in steps[i:]))
        if i == 0:
            ref = c, measured[0][0]
            if not fixed:
                assert c != ai**3 * bare / (h[0]**2 * prod(s[-2] for s in steps))
    return ref


def main():
    count = 0
    for seed in range(1, 25):
        widths = [1, 2, 2, 3] + [3]*(seed % 5)
        n = sum(widths) + seed % 4 + 1
        a = Q(1, 32*3**n)
        bare = Q(91+seed)
        old, a1 = check(bare, a, [1]*n, seed, True)
        new, a2 = check(bare, a, widths, seed, False)
        assert a2/a1 == new/old
        for sample in (Q(0), Q(1, 5), Q(7, 3)):
            uv = 3*(a/bare)**2*sample
            assert 3*a2**2*sample/new**2 == 3*a1**2*sample/old**2 == uv
        count += n+len(widths)+2
    print(f"Passed {count} calibrated tails on 24 pairs of schedules")


if __name__ == "__main__":
    main()

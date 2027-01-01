"""Deterministic checks for periodic-vacuum.md, with no path integral inputs."""
from fractions import Fraction as Q
from math import cos, pi, sqrt
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_np_periodic import add, adj, eye, mul, overlap, positive, wilson


def constant_links():
    count = 0
    for n in (16, 18, 27, 32, 54, 81, 243, 729):
        angle = n**(-1.5)
        for indices in ((0,)*4, (0, 1, 0, 0), (0, 0, 0, -1),
                        (1, 1, 1, -1), (n//2,)*4):
            d = overlap(wilson([2*pi*j/n for j in indices], angle))
            gram = mul(adj(d), d)
            bound = (angle/4)**2 if not any(indices) else (1/(3*n))**2
            assert positive(add(gram, eye(12), -bound))
            if not any(indices):
                # The two spin blocks give multiplicities 8 and 4.
                w = 1-2*cos(angle)
                values = [(1+w/sqrt(w*w+k*k*(1-cos(angle)**2)))/2
                          for k in (1, 2)]
                assert abs(sum(gram[i][i] for i in range(12))
                           - 8*values[0]-4*values[1]) < 1e-13
                assert 1/(values[0]*n**4) < 5/n
            count += 1
    return count


def shell_bound(n):
    # Use the larger inverse squared max-norm weight. Include the last
    # partial shell on even tori. No floating point at the singular mode.
    m = n//2
    shells = [min(n, 2*k+1)**4-min(n, 2*k-1)**4 for k in range(1, m+1)]
    assert sum(shells) == n**4-1
    s = sum(Q(w, (n*k)**2) for k, w in enumerate(shells, 1))
    assert s <= Q(80*m*(m+1), 2*n*n)
    assert Q(n**3, n**4) == Q(1, n)


def ratios():
    for j in range(1, 26):
        a, beta, c = Q(1, 3**j), Q(63+j), Q(j+2, j+7)
        # Arbitrary compensated weights in the two measured sectors.
        vac, num = Q(1, 7**j), Q(j, 13)
        for comp in (1, 3**j, Q(1, 11**j)):
            b = vac*comp
            pair = comp*(a*c/beta)**2*num
            assert 3*pair/(b*c**2) == 3*(a/beta)**2*num/vac


if __name__ == "__main__":
    count = constant_links()
    for n in range(2, 130):
        shell_bound(n)
    ratios()
    print(f"Passed {count} periodic blocks, 128 shell counts and 75 ratios")

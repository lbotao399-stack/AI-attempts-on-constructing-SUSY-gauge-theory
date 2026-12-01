"""Exact checks for the auxiliary shift and the periodic partition-function theorem."""

from itertools import product
from math import comb

from sympy import I, Matrix, Rational, diff, eye, factorial2, symbols, zeros


def check_gaussian_derivative():
    # Normalized moments of (x + iY)^m for density exp(-c Y^2/2).
    x, c = symbols("x c", positive=True)
    moments = [
        sum(comb(m, 2*r)*(-1)**r*factorial2(2*r-1)*x**(m-2*r)/c**r
            for r in range(m//2 + 1))
        for m in range(14)
    ]
    for m in range(13):
        assert (diff(moments[m], x)-c*x*moments[m]+c*moments[m+1]).expand() == 0


def check_shifted_trace():
    # The five oriented A4* steps, and exact non-normal, noncommuting U(2) links.
    steps = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1, -1, -1, -1)]
    sites = list(product(range(2), repeat=4))
    links = {}
    for n, step in enumerate(sites):
        for j in range(5):
            links[step, j] = Matrix([[n+I*j, 1-j], [2*I+n-j, n+j*I+1]])/7
    size, volume = 2, len(sites)
    kappa = Rational(3, 5)
    h = symbols("h", real=True)
    norm_squared = 0
    x = []
    for site in sites:
        divergence = zeros(size)
        norm_at_site = 0
        for j, step in enumerate(steps):
            prev_site = tuple((a-b) % 2 for a, b in zip(site, step))
            current = links[site, j]
            prev = links[prev_site, j]
            divergence += current*current.H - prev.H*prev
            norm_at_site += (current*current.H).trace().expand()
        norm_squared += norm_at_site
        x.append((divergence+kappa*(norm_at_site/size-5)*eye(size)).expand())
    assert all(m.H == m for m in x)
    trace = sum(m.trace() for m in x)
    shifted_sum = sum(((m+h*eye(size))**2).trace() for m in x)
    unshifted_sum = sum((m*m).trace() for m in x)
    assert trace == kappa*(norm_squared-5*size*volume)
    assert (shifted_sum-unshifted_sum-2*h*trace-size*volume*h**2).expand() == 0
    assert (shifted_sum-(trace+size*volume*h)**2/(size*volume)).expand() > 0


def check_one_site_abelian_pfaffian():
    # All differences and adjoint commutators vanish for U(1) on one site.
    # Order the fermions as eta, the five psi, and the ten chi.
    bars = symbols("u0:5")
    matrix = zeros(16)
    for j, u in enumerate(bars, start=1):
        matrix[0, j] = -u
        matrix[j, 0] = u
    assert matrix.rank() == 2 and matrix.det() == 0


if __name__ == "__main__":
    check_gaussian_derivative()
    check_shifted_trace()
    check_one_site_abelian_pfaffian()
    print("Auxiliary derivative: Gaussian moments 0 through 12, including the moving-contour term.")
    print("Periodic 2^4 U(2): exact trace shift, square difference and strict trace bound.")
    print("Periodic one-site U(1): generic fermion matrix rank 2 of 16, Pfaffian zero.")

"""Exact moments for the centered cap and both physical source directions."""

from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
from runpy import run_path

from sympy import Matrix, Poly, eye, integrate, legendre, symbols, zeros


def centered_cap():
    x = symbols("x")
    kernel = sum((2*j + 1)*legendre(j, 0)*legendre(j, x) for j in range(11))
    for degree in range(11):
        moment = integrate(kernel*x**degree, (x, -1, 1))/2
        assert moment == int(degree == 0)
    count = 0
    for degrees in product(range(6), repeat=4):
        total = sum(degrees)
        if total > 5:
            continue
        # A radial line z=(2,-3,6)x has |z|^2=49x^2.
        scalar, *vector = degrees
        polynomial = (1-49*x*x)**scalar * (1+49*x*x)**(5-total)
        for slope, degree in zip((4, -6, 12), vector):
            polynomial *= (slope*x)**degree
        assert Poly(polynomial, x).degree() <= 10
        assert polynomial.subs(x, 0) == int(sum(vector) == 0)
        count += 1
    assert count == comb(9, 4)
    return count


def determinant(n, a, electric, magnetic, native_rows):
    t = n//3
    rows = [native_rows(lag, n, a, electric, magnetic) for lag in (t-1, t, t+1)]
    c1, c2 = rows[1][:2]
    tau1, tau2, s1, s2 = [(z-y)/2 for y, z in zip(rows[0][2:], rows[2][2:])]
    return s2*tau1-s1*tau2, c1*tau2-c2*tau1


def check_anchors():
    native_rows = run_path(str(Path(__file__).with_name("check_ward_flux_orientation.py")))["row_at"]
    a, field = Fraction(2591, 2592), Fraction(3, 5)
    kappa = (a - 1/a)/2
    for n in (36, 39, 42, 45):
        t = n//3
        f, b = [a**(lag-1)/(1+a**n) for lag in (t, n-t)]
        amplitude = 8*kappa*field**4*(f*f-b*b)
        uniform = determinant(n, a, [field]*n, field, native_rows)
        assert uniform == (kappa*amplitude, amplitude)
        bonds = [Fraction(0)]*n
        bonds[0], bonds[t+1] = field, -field
        electric = [(value + bonds[i-1])/2 for i, value in enumerate(bonds)]
        correlations = [
            sum(value*electric[(i+lag) % n] for i, value in enumerate(electric))/n
            for lag in (t-1, t, t+1)
        ]
        assert correlations == [0, -field**2/(4*n), -field**2/(2*n)]
        x_minus, x_zero, x_plus = correlations
        pulse = determinant(n, a, electric, 0, native_rows)
        assert pulse == (0, -4*(a+1/a)*b*f*x_zero*(x_plus-x_minus))
        assert uniform[0]*pulse[1] != uniform[1]*pulse[0]
        free_links = 4*n**4-(n**4-1)
        assert 3*(2*free_links)//2 == 9*n**4+3


def check_mass_cap():
    periods = (36, 39, 42, 45)
    for n in periods:
        shift = zeros(n)
        for j in range(1, n):
            shift[j, j-1] = 1
        shift[0, n-1] = -1
        assert (eye(n)-shift).det(method="domain-ge") == 2
    masses = (Fraction(-1, 2592), Fraction(0), Fraction(1, 2592))
    for n, mass in product(periods, masses):
        a = Fraction(5, 2) + mass
        c = (a*a + Fraction(7, 4))/(2*a)
        d, y2 = 2*(a-c), 4*(c*c-1)
        assert c > 1 and d > 0 and y2 == d*d+3
        # AP scalar resolvent, using the original period-three pulse recurrence.
        coeff, shift = [Fraction(1), c], [Fraction(0), -1/(2*a)]
        for _ in range(1, n):
            coeff.append(2*c*coeff[-1]-coeff[-2])
            shift.append(2*c*shift[-1]-shift[-2])
        initial = -shift[n]/(1+coeff[n])
        arc = [v*initial+w for v, w in zip(coeff, shift)]
        t = n//3
        vt, vp = (arc[i-1]-arc[i+1] for i in (t, t+1))
        jprod, vprod = arc[t]*arc[t+1], vt*vp
        assert min(jprod, vprod) > 0
        delta = (vprod+d*d*jprod)/(8*n)
        numerator = d*(vprod+y2*jprod)/(16*n)
        assert d/2 < numerator/delta < y2/(2*d)

    # The trace comparison needs Q to commute with H; P need not commute.
    h = Matrix.diag(-2, -1, 1, 2)
    q = Matrix.diag(0, 1, 1, 0)
    vec = Matrix([1, 2, 2, 1])
    p = vec*vec.T/(vec.T*vec)[0]
    assert p*p == p and (p*h).trace() == 0 and p*h != h*p
    for q in (q, eye(4)-q, Matrix.diag(0, 0, 1, 1)):
        assert ((q-p)*h).trace() == ((q-p)*h*q + p*h*(q-p)).trace()


def axis_trees():
    edges = list(combinations(range(4),2))
    trees = []
    for trial in combinations(range(6),3):
        groups = [{i} for i in range(4)]
        for idx in trial:
            x,y = edges[idx]
            joined = [part for part in groups if x in part or y in part]
            groups = [part for part in groups if part not in joined]+[set.union(*joined)]
        if len(groups)==1:
            trees.append(trial)
    assert len(trees)==16
    for weights in product(range(3),repeat=6):
        tree = max(trees,key=lambda t:sum(weights[i] for i in t))
        for i,(x,y) in enumerate(edges):
            reached = {x}
            for _ in range(3):
                for j in tree:
                    if weights[j]>=weights[i] and reached.intersection(edges[j]):
                        reached.update(edges[j])
            assert y in reached
    triangle = {0,1,3}  # 01, 02, 12
    assert max(len(triangle.intersection(t)) for t in trees)==2
    assert max(len({0,1,2}.intersection(t)) for t in trees)==3
    assert max(len({0,5}.intersection(t)) for t in trees)==2
    print('Six-plane bottleneck paths passed for 729 weight assignments on 16 axis trees.')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = centered_cap()
    check_anchors()
    check_mass_cap()
    axis_trees()
    print(f"{count} quaternion monomials, 11 reproducing moments, "
          "two spin-trace anchors at four periods, 12 cap pulse recurrences, "
          "and three projection trace identities passed.")

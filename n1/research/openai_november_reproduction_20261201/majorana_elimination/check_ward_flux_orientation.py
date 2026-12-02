"""Exact checks for the signed Ward determinant on matched periodic Cartan fluxes."""
from fractions import Fraction as F
from itertools import combinations, product


def blade(*indices):
    """Euclidean Clifford product returned as sign and a four-bit basis blade."""
    sign, bits = 1, 0
    for mu in indices:
        sign *= (-1)**((bits >> (mu+1)).bit_count())
        bits ^= 1 << mu
    return sign, bits


def reader(sink, probe, b, f, projection):
    # -tr(gamma_0^projection sink S probe), C^-1 probe^T C = -probe.
    propagator = [((), (b-f)/2), ((0,), (b+f)/2)]
    result = F(0)
    for (left, x), (middle, z), (right, y) in product(sink, propagator, probe):
        sign, rem = blade(*(((0,)*projection)+left+middle+right))
        if rem == 0:
            result -= 4*sign*x*z*y
    return result


def row_at(lag, n, a, electric, magnetic):
    f, b = [a**(s-1)/(1+a**n) for s in (lag,n-lag)]
    totals = [F(0)]*6
    for origin, source in enumerate(electric):
        sink = electric[(origin+lag) % n]
        probe = [((0,1), source), ((1,2), magnetic)]
        chi = [((0,1), sink), ((1,2), magnetic)]
        mixing = [((1,), sink)]
        current = [((1,), -sink), ((0,1,2), magnetic)]
        for j, mark in enumerate((chi,mixing,current)):
            for projection in (0,1):
                totals[2*j+projection] += reader(mark,probe,b,f,projection)/n
    return totals


def electric_shape(n):
    k, t = n//36, n//3
    # Distinct rational leaf readings check the combinatorics before any
    # sine is substituted. Clover averages include both adjacent time faces.
    bonds = [F(0)]*n
    for j in range(-3*k,3*k):
        bonds[j % n] = F(3)
    for j in range(t-k,t+k):
        bonds[j] = F(-5)
    return [(v+bonds[j-1])/2 for j,v in enumerate(bonds)]


def check_rows():
    for n, m in product((36,39,72), (F(-1,2),F(-1,2592),F(1,2592))):
        a, t, magnetic = 1+m, n//3, F(2)
        f, b = [a**(s-1)/(1+a**n) for s in (t,n-t)]
        slope = (a-1/a)/2
        for electric, correlation in (([F(3)]*n,F(9)),
                                      (electric_shape(n),F(-30*(n//36),n))):
            for h in (t-1,t,t+1):
                assert sum(v*electric[(i+h) % n] for i,v in enumerate(electric))/n == correlation
            center = row_at(t,n,a,electric,magnetic)
            left, right = [row_at(h,n,a,electric,magnetic) for h in (t-1,t+1)]
            tau1,tau2,s1,s2 = [(r-l)/2 for l,r in zip(left[2:],right[2:])]
            p, delta = s2*tau1-s1*tau2, center[0]*tau2-center[1]*tau1
            assert delta == 8*slope*correlation*magnetic**2*(f**2-b**2)
            assert p == slope*delta
            assert p != 0
    print('18 original spin-trace determinants and their denominators passed')


def check_flux():
    for n in (36,39):
        def link(x, mu):
            total = 0
            for i,j in ((0,1),(1,2)):
                if mu == j:
                    total += x[i]
                if mu == i and x[i] == n-1:
                    total -= n*x[j]
            return total % n**2

        def step(x, mu):
            new = list(x)
            new[mu] = (new[mu]+1) % n
            return tuple(new)

        for x in product((0,1,n-2,n-1), repeat=4):
            for i,j in combinations(range(4), 2):
                phase = (link(x,i)+link(step(x,i),j)-link(step(x,j),i)-link(x,j)) % n**2
                assert phase == int((i,j) in ((0,1),(1,2)))
        for charge in (-1,1):
            residues = [(4*j+charge) % (2*n) for j in range(n)]
            distances = [min(j,2*n-j) for j in residues]
            assert min(distances) == 1
            assert max(distances.count(j) for j in set(distances)) <= 2
    print('quantized flux on both parities, seams and charged toron gap passed')


def check_constants():
    # From cos and sin, v=sin^2(u/2)<1/40000. The exact energy identity
    # eliminates the orbit widths before the uniform rational comparison.
    assert (12-F(76,40000))/48 > F(2499,10000)
    assert -40+F(112,40000) < 0
    assert F(81,100)*96 > 72
    relative = F(8*1200**2*66,36**21) / F(8*2499,4*10000*2592**3)
    assert relative < F(1,10**13)
    print('matched magnitude ratio and full conditional center error passed')


if __name__ == '__main__':
    check_rows()
    check_flux()
    check_constants()

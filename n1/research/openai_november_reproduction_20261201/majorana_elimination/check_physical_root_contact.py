"""Exact checks of the local spin algebra, spatial block variance, and Wilson contact signs."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, floor, prod


def star_operator(vector):
    # Four times the sum of J_i dot J_j for six spin-1/2 links.
    out = [-15*v for v in vector]
    for i, j in combinations(range(6), 2):
        for state, v in enumerate(vector):
            if v:
                swap = ((state >> i) ^ (state >> j)) & 1
                out[state ^ (swap << i) ^ (swap << j)] += 2*v
    return out


def check_gauss_star():
    values = [2*s*(s+1)-9 for s in range(4)]
    ranks = [0]*4
    for state in range(64):
        basis = [int(i == state) for i in range(64)]
        total = [Q(0)]*64
        for index, value in enumerate(values):
            other = [v for v in values if v != value]
            column = basis
            for shift in other:
                column = [a-shift*b for a, b in zip(star_operator(column), column)]
            norm = prod(value-shift for shift in other)
            column = [Q(a, norm) for a in column]
            assert star_operator(column) == [value*v for v in column]
            ranks[index] += column[state]
            total = [a+b for a, b in zip(total, column)]
        assert total == basis
    multiplicities = [rank/(2*s+1) for s, rank in enumerate(ranks)]
    assert multiplicities == [5, 9, 5, 1]
    assert Q(-6, 2)*Q(3, 8) == Q(-9, 8)
    print('six half-spin link multiplicities:', [int(n) for n in multiplicities])


def maxwell_block(side):
    # Exact Fourier kernel of I-Pi for parallel 01 plaquettes at equal time.
    # The zero Fourier mode belongs to I-Pi on a periodic finite torus.
    cosines = {2: [1, -1], 4: [1, 0, -1, 0]}[side]
    entries = []
    for momentum in product(range(side), repeat=4):
        lengths = [2*(1-cosines[p]) for p in momentum]
        q = 1-Q(sum(lengths[:2]), sum(lengths)) if any(lengths) else Q(1)
        entries.append((momentum[1:], q))
    sites = list(product(range(side), repeat=3))
    cov = {}
    for shift in sites:
        cov[shift] = sum(
            value*cosines[sum(p*x for p, x in zip(spatial, shift)) % side]
            for spatial, value in entries) / side**4
    diagonal = cov[0, 0, 0]
    assert diagonal == (1+Q(1, side**4))/2
    variance = 6*sum(v*v for v in cov.values())/len(sites)
    assert 0 < variance <= 6*diagonal/len(sites)
    assert variance == {2: Q(397, 1536), 4: Q(12881081, 481689600)}[side]
    print('Maxwell torus', side, 'parallel spatial mean variance', variance)


def log_ratio(x):
    z = (x-1)/(x+1)
    count = 32
    lo = 2*sum(z**(2*j+1)/(2*j+1) for j in range(count))
    hi = lo+2*z**(2*count+1)/((2*count+1)*(1-z*z))
    return lo, hi


def bessel(order, x):
    # Pull out (x/2)^order/order!; all remaining coefficients are positive.
    term = value = Q(1)
    k = 0
    while True:
        ratio = (x/2)**2/((k+1)*(order+k+1))
        if ratio < 1 and term*ratio/(1-ratio) < Q(1, 10**14):
            return value, value+term*ratio/(1-ratio)
        term *= ratio
        value += term
        k += 1


def contact_signs(side):
    log2 = log_ratio(Q(2))
    e = side.bit_length()-1
    residual = log_ratio(Q(side, 2**e))
    # Outward dyadics keep the exact series inexpensive.
    scale = 2**42
    lo = Q(floor(4*(e*log2[0]+residual[0])*scale), scale)
    hi = Q(ceil(4*(e*log2[1]+residual[1])*scale), scale)
    signs = []
    for ell in range(15):
        d = ell+1
        a = bessel(d+1, lo)[0]
        b = bessel(d+1, hi)[1]
        c = bessel(d, lo)[0]
        f = bessel(d, hi)[1]
        ratio = lo*a/(2*(d+1)*f), hi*b/(2*(d+1)*c)
        qlo, qhi = ell/hi+ratio[0], ell/lo+ratio[1]
        assert qlo >= 1-Q(5, 2)/hi
        assert qhi <= 1+(d+Q(1, 2))**2/(2*hi**2)
        left = 3*qlo-Q(ell*(ell+2))/lo
        right = 3*qhi-Q(ell*(ell+2))/hi
        assert left > 0 or right < 0
        signs.append(1 if left > 0 else -1)
    first = signs.index(-1)
    assert first == 6
    assert signs == [1]*first+[-1]*(15-first)
    print('N', side, 'first negative joined multiplet ell=2j', first)


if __name__ == '__main__':
    check_gauss_star()
    for side in (2, 4):
        maxwell_block(side)
    for side in (36, 39, 45, 48):
        contact_signs(side)

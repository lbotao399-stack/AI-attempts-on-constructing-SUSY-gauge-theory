"""Rational enclosures of the two Wilson coefficients from their Maxwell curl symbols."""
from fractions import Fraction
from math import comb


def pair_moments(order):
    # t=2+2 cos(k), so the constant Fourier coefficient of t^j is binom(2j,j).
    one = [comb(2*j, j) for j in range(order+2)]
    pair, marked = [], []
    for n in range(order+1):
        weights = [comb(n,j) for j in range(n+1)]
        pair.append(sum(w*one[j]*one[n-j] for j,w in enumerate(weights)))
        marked.append(sum(w*one[j+1]*one[n-j+1] for j,w in enumerate(weights)))
    return pair, marked


def enclose(limit, base, weights, pair):
    # weights[j]=4 E[f A^j], A=t0+t1. The independent B=t2+t3 has moments pair.
    # r=(8-A)/(16-A-B). Truncate base-E[f r], using 0<=r<=1 for the tail.
    truncation = 0
    for n in range(limit):
        term = sum(comb(n,j)*(8*weights[j]-weights[j+1])*pair[n-j] for j in range(n+1))
        assert term >= 0
        truncation = 16*truncation+term
    denominator = 4*16**limit
    tail = sum(comb(limit,j)*weights[j]*pair[limit-j] for j in range(limit+1))
    upper = base-Fraction(truncation,denominator)
    return upper-Fraction(tail,denominator), upper


def coefficients(limit):
    pair, marked = pair_moments(limit+2)
    clover = [16*pair[j]-marked[j] for j in range(limit+2)]
    cos_defect = [8*pair[j]-pair[j+1] for j in range(limit+2)]
    c_low,c_high = enclose(limit,Fraction(1,2),cos_defect,pair)
    v_low,v_high = enclose(limit,2,clover,pair)
    assert c_low < c_high < 0 and 0 < v_low < v_high
    return {'c_j inside first plane': (c_low,c_high), 'one-color clover variance': (v_low,v_high),
            'commutator ribbon': (12+48*c_high**2,12+48*c_low**2),
            'complementary clover determinant': (6*v_low**2,6*v_high**2)}


def main():
    if not __debug__:
        raise RuntimeError('Run with certificate assertions enabled')
    coarse=coefficients(64)
    fine=coefficients(192)
    expected = {'c_j inside first plane': (-68876,-68874),
                'one-color clover variance': (342326,342331),
                'commutator ribbon': (12227695,12227702),
                'complementary clover determinant': (703125,703141)}
    for name,(lo,hi) in fine.items():
        assert coarse[name][0] <= lo < hi <= coarse[name][1]
        lower,upper = expected[name]
        assert lower < lo*10**6 < hi*10**6 < upper
        print(f'{name}: ({lower}, {upper}) in millionths')


if __name__=='__main__':
    main()

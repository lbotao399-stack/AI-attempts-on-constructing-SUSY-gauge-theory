"""Interval enclosure of the angular central coefficient of the limiting Ward mass."""
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod

from mpmath import iv


def main():
    iv.dps = 38
    cutoff = 20
    sums = [iv.mpf(0) for _ in range(8)]
    for indices in combinations_with_replacement(range(cutoff+1), 3):
        k2 = sum(i*i for i in indices)
        if k2 == 0:
            continue
        multiplicity = 2**sum(i!=0 for i in indices) * 6 // prod(
            factorial(count) for count in Counter(indices).values())
        q = 2*iv.pi*iv.sqrt(k2)
        lift = (2*iv.pi)**4*(k2*k2 + sum(i**4 for i in indices))/8
        third = iv.exp(-q/3)
        winding = third**3
        inverse_sinh = 2*winding/(1-winding**2)
        coth = (1+winding**2)/(1-winding**2)
        tanh_third = (1-third**2)/(1+third**2)
        reading = 2*q*(third**2+third**4)/(1-winding**2)
        first = 1/q + tanh_third/3 - coth
        second = first**2 - 1/q**2 + (1-tanh_third**2)/9 + inverse_sinh**2
        lap = (second+2*first/q)*reading
        terms = (reading, lift*reading,
                 (4*coth-8/q)*inverse_sinh/6, -2*coth*inverse_sinh,
                 (lift*(lap+8*first*reading/q)+4*q*q*reading)/6, -lap/6,
                 -lift*reading*inverse_sinh**2, reading*inverse_sinh**2)
        for i, term in enumerate(terms):
            sums[i] += multiplicity*term
    k = cutoff+1
    tail = iv.mpf(26*200*11**5*k**7)/50**k/(1-(iv.mpf(k+1)/k)**7/50)
    assert tail < iv.mpf('0.000000000000000003254')
    error = iv.mpf([-1,1])*tail
    norm, moment, ds, dt, cs0, cs1, ct0, ct1 = [s+error for s in sums]
    norm += iv.mpf(3)/2
    beta = moment/norm
    assert iv.mpf(3.48465334508609) < norm and norm < iv.mpf(3.48465334508612)
    assert iv.mpf(768.948026678249) < beta and beta < iv.mpf(768.948026678252)
    cs, ct = cs0 + beta*cs1, ct0 + beta*ct1
    def coefficient(variance):
        return 2*((3*cs+ct)/4 + 2*beta*(dt-ds-iv.mpf(2)/9)*variance)/(3*norm)
    for name,variance,lo,hi in (
        ('diagonal',0,'-6.144094661','-6.144094659'),
        ('axis',iv.mpf(3)/16,'-21.953724037','-21.953724035'),
        ('sphere',iv.mpf(1)/16,'-11.413971120','-11.413971117')):
        answer = coefficient(variance)
        assert iv.mpf(lo) < answer and answer < iv.mpf(hi)
        print(name, lo, hi)


if __name__ == '__main__':
    main()

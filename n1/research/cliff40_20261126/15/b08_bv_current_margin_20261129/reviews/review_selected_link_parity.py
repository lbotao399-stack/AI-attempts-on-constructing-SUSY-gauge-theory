#!/usr/bin/env python3
"""Independent rational check of the parity endpoint used by another author.

This checks a Bessel endpoint and constants only. It evaluates no physical
source integral and adds no new primary scientific verification group.
"""

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path


def interval_bessel(order, argument, count=240):
    half = Fraction(argument, 2)
    partial = sum((half**(2*k+order) / (math.factorial(k)*math.factorial(k+order)) for k in range(count)), Fraction())
    first_omitted = half**(2*count+order) / (math.factorial(count)*math.factorial(count+order))
    ratio = half**2 / ((count+1)*(count+order+1))
    assert 0 < ratio < 1
    return partial, partial + first_omitted/(1-ratio)


def scaled(lower, upper):
    scale = 10**24
    lo = (lower*scale).numerator//(lower*scale).denominator
    value = upper*scale
    hi = -((-value.numerator)//value.denominator)
    assert Fraction(lo,scale) < lower < upper < Fraction(hi,scale)
    return {'lower_integer':lo, 'upper_integer':hi, 'denominator':scale}


def main():
    finite = {0:[Fraction(),Fraction()],1:[Fraction(),Fraction()]}
    for n in range(1,15):
        lo, hi = interval_bessel(n,84)
        parity = (n-1)%2
        finite[parity][0] += (Fraction(2*n,84)*lo)**2
        finite[parity][1] += (Fraction(2*n,84)*hi)**2
    lo, hi = interval_bessel(1,168)
    full_lo, full_hi = lo/84, hi/84
    even_lo = finite[0][0]/((full_hi+1)/2)
    even_hi = finite[0][1]/((full_lo+1)/2)
    odd_lo = finite[1][0]/((full_hi-1)/2)
    odd_hi = finite[1][1]/((full_lo-1)/2)
    assert even_hi < Fraction(81,100) < Fraction(1369,1600)
    assert odd_hi < Fraction(1369,1600)
    assert Fraction(37,40)+Fraction(1,80)==Fraction(15,16)
    assert Fraction(12,36**104)<Fraction(1,80)
    assert Fraction(36**3,48)>276
    assert 2*36**3+3==93315
    assert 4*36**3+3==186627
    # Complete sign-pattern count squared in the two-history matrix,
    # not a same-history replacement or a second square on the Gram.
    assert (4*36**3+3)**2 == 34829637129
    result={
        'reviewer':'ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit',
        'review_type':'independent exact arithmetic; not new primary groups',
        'method':'direct factorial sums, 240 positive terms and geometric remainder',
        'argument':84,
        'even_fraction_squared':scaled(even_lo,even_hi),
        'odd_fraction_squared':scaled(odd_lo,odd_hi),
        'strict_common_bound_squared':'1369/1600',
        'original_physical_integrals_evaluated':0,
        'new_completion_credit':0,
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=='__main__':
    main()

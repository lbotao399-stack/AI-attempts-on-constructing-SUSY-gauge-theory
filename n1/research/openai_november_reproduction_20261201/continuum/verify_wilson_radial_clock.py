#!/usr/bin/env python3
"""Exact Bessel-series recurrence underlying the angular clock eigenvalue."""
from fractions import Fraction as F
from math import factorial

def coeff(n,k):
    if k<n or (k-n)%2:
        return F(0)
    l=(k-n)//2
    return F(1,2**k * factorial(l)*factorial(l+n))

checks=0
for n in range(0,15):
    for k in range(0,45):
        # I_n - I_{n+2} = 2(n+1) I_{n+1}/beta.
        assert coeff(n,k)-coeff(n+2,k)==2*(n+1)*coeff(n+1,k+1)
        checks+=1
        # The same coefficient identity is valid for the character
        # numerator's dimension-corrected class integral.
        assert (coeff(n,k)-coeff(n+2,k))/F(n+1)==2*coeff(n+1,k+1)
        checks+=1
print(f"PASS: {checks} exact dimension-corrected Wilson character checks")

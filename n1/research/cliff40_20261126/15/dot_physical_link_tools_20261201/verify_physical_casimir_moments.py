#!/usr/bin/env python3
"""Exact noncommuting Schatten and cutoff-constant diagnostics."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
import json
import sympy as S

def psd(A):
    return A==A.T and A[0,0]>=0 and A[1,1]>=0 and A.det()>=0
def check_schatten():
    n=0
    for z,rad,N in product([1,2,4],[1,3,7],[2,3,5,9]):
        Y=S.diag(2,7)
        X=S.Matrix([[2+S.Rational(z,8),S.Rational(z,5)],
                    [S.Rational(z,5),7-S.Rational(z,9)]])
        R=S.diag(1,rad)
        a,b=S.Rational(1,2),S.Rational(3,2)
        assert psd(X-a*Y) and psd(b*Y-X)
        assert X*Y!=Y*X
        if rad>1:assert X*R!=R*X
        Z=(X**N).trace(); ZY=(Y**N).trace()
        W=(R*X**N).trace()
        # tr((R^1/2 X R^1/2)^N)=tr((R X)^N), no radicals.
        til=( (R*X)**N ).trace()
        assert W**N<=Z**(N-1)*til
        assert W**N*ZY<=(b/a)**N*Z**N*((R*Y)**N).trace()
        n+=1
    return n
def check_constants():
    n=0
    for beta,k,s,N in product([Q(4),Q(40,3),Q(123)],range(7),[1,4,9,26],[36,63,99]):
        J0=-(-3*beta.numerator//beta.denominator)+256+64*(k+1)**2
        J=J0+N**3+24*s*(k+1)*(J0+2)
        # Substitute the pessimistic rational logarithm inequalities
        # used in the proof, keeping the full prefactor and volume term.
        margin=Q(N*J,6)-Q(12*N**4,2592)-2*s-(s-1)*(2*k+1)*N*(J0+2)
        assert margin>1
        if beta==4:
            for l in [J0,J0+4,2*J0]:
                assert 2**l* beta**l <= 2**l * factorial(l+1)  # coarse check
                lam=(beta/2)**l/factorial(l+1)
                assert lam<=Q(1,2**l)
                assert ((l+2)**(2*k))**2<=2**l
                assert (l+1)**8<=2**l
        n+=1
    return n
if __name__=='__main__':
    print(json.dumps({"exact_noncommuting_trace_controls":check_schatten(),
                      "exact_tail_constant_controls":check_constants(),
                      "original_interacting_gauge_integral_evaluated":False,
                      "negative_endpoint_sign_claimed":False},sort_keys=True))

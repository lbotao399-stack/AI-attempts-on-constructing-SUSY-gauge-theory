"""Exact SU(2) one-cut estimator and normalization negative controls. Python stdlib only."""
from fractions import Fraction as Q
from math import comb, factorial


def mult(k, n):
    """Multiplicity of chi_n in chi_1**k, by SU(2) Clebsch–Gordan reflection."""
    if k < n or (k-n)%2:
        return 0
    j=(k-n)//2
    return comb(k,j) - (comb(k,j-1) if j else 0)


def bounds(n,beta,kmax=104):
    """P_n(beta)=integral exp(beta*w)*chi_n, w=chi_1/2; rational enclosure."""
    total=sum((beta/2)**k*Q(mult(k,n),factorial(k)) for k in range(kmax+1))
    # multiplicity <= 2**k, since total representation dimension is 2**k.
    tail=beta**(kmax+1)/factorial(kmax+1)/(1-beta/Q(kmax+2))
    return total,total+tail


def cut_diff(n,beta,delta,c):
    # Sign of b_n, times positive e^(beta+delta):
    # e^delta*P_n(beta)-c*P_n(beta+delta).
    a,A=bounds(n,beta)
    b,B=bounds(n,beta+delta)
    s=sum(delta**k/factorial(k) for k in range(105))
    S=s+delta**105/factorial(105)/(1-delta/Q(106))
    return s*a-c*B,S*A-c*b


def check():
    # Original E07 beta=8, delta=1/2, original spin-2 witness.
    lo,hi=cut_diff(4,Q(8),Q(1,2),Q(1))
    assert lo<hi<0
    print("native beta=8 complement: negative spin-2 transfer mode (exact fractions)")
    # Stronger logical negative control: admitted density strictly positive at every w.
    lo,hi=cut_diff(24,Q(8),Q(1,2),Q(1,2))
    assert lo<hi<0
    print("strictly positive mask m>=1/2: negative spin-12 transfer mode (exact fractions)")
    # Independent G2 normalization obstruction: physical AP trace >=1, normalized floor fails.
    for n in range(1,31):
        trace = 1+Q(1,2)**n
        reduced = Q(1,4)**n*trace
        assert trace>=1 and 0<reduced<2*Q(1,4)**n
    print("AP trace floor does not imply externally fixed reduced denominator floor")
    # Exact positive-kernel control: c*=0 can coexist with a nonzero trivial-mode lower bound.
    # a_n=2^-n, b_n=4^-n gives b_n/a_n=2^-n->0, but b_0=1.
    assert all(Q(1,4)**n/Q(1,2)**n == Q(1,2)**n for n in range(40))
    # In the diagonal eigenbasis, T_m-|e0><e0| has eigenvalues (0,b_1,b_2,...), hence PSD.
    print("rank-one floor can hold with no positive all-mode relative multiplier")


if __name__=="__main__":
    check()

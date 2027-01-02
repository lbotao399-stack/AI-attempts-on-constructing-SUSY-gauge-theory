"""Ordered source exponent, double hits, parity and barycentric normal directions."""
from fractions import Fraction
from itertools import product, combinations
from math import factorial
from random import Random

def plus(P,Q):
    A = P.copy()
    for k,v in Q.items():
        A[k] = A.get(k,0) + v
    return {k:v for k,v in A.items() if v}

def times(P,Q):
    A = {}
    for I,x in P.items():
        for J,y in Q.items():
            if set(I).isdisjoint(J):
                z = (-1)**sum(i>j for i in I for j in J)
                k = tuple(sorted(I+J))
                A[k] = A.get(k,0)+z*x*y
    return {k:v for k,v in A.items() if v}

def diff(P,x):
    return {tuple(i for i in I if i!=x):(-1)**I.index(x)*v
            for I,v in P.items() if x in I}

def exp(P):
    Z = T = {():1}
    for n in range(1,7):
        T = times(T,P)
        assert all(v%factorial(n)==0 for v in T.values())
        Z = plus(Z,{k:v//factorial(n) for k,v in T.items()})
    assert not T
    return Z

# Negative letters are odd sources. Nonlinear coefficients in their
# exponent run through all degrees. Even nilpotent sources can also
# be realized as disjoint pairs of odd sources.
rng = Random(68213)
for ns in (2,3,4,5):
    slots = list(range(6))
    S = {}
    for n in range(1,ns+1):
        for U in combinations(range(-ns,0),n):
            for _ in range(3):
                T = tuple(sorted(rng.sample(slots,2*rng.randrange(3)+n%2)))
                S = plus(S,{U+T:rng.randrange(-5,6)})
    Z = exp(S)
    for i,j in combinations(slots,2):
        L = diff(diff(Z,j),i)
        M = diff(diff(S,j),i)
        K = times(diff(S,i),diff(S,j))
        assert L == times(plus(M,K),Z)
        for p in (0,1):
            P = {(7,) if p else ():1}
            E = diff(diff(times(P,Z),j),i)
            assert E == times(P,L)
            # Check each ordered split before summing monomials.
            for U,V in product(S,repeat=2):
                B,C = [tuple(x for x in T if x<0) for T in (U,V)]
                X,Y = [tuple(x for x in T if x>=0) for T in (U,V)]
                lhs = times(P,times(diff({U:1},i),diff({V:1},j)))
                b,c = len(B),len(C)
                rhs = times(times({B:1},{C:1}),
                            times(P,times(diff({X:1},i),diff({Y:1},j))))
                assert lhs == {z:v*(-1)**(p*(b+c)+b*c+b) for z,v in rhs.items()}

for b,c,p,q in product(range(2),repeat=4):
    assert (b*c+c*(b+1)-b*(c+1)-(b+1)*(c+1))%2==1
    assert (q*b+q*(p+b))%2==p*q%2

for n in range(2,9):
    m = [rng.randrange(1,8) for _ in range(n)]
    A = range(n)
    def d(I,i,j):
        return int(i==j)-Fraction(m[i]*(j in I),sum(m[k] for k in I))
    for s in range(1,n):
        for B in combinations(A,s):
            for j in A:
                lifted = sum(d(A,i,j) for i in B)
                r = Fraction(sum(m[i] for i in B),sum(m))
                assert lifted==int(j in B)-r
                for i in B:
                    assert d(B,i,j)==d(A,i,j)-Fraction(m[i],sum(m[k] for k in B))*lifted
print("All double deletions, split signs, odd bracket signs and weighted normal lifts passed")

"""Independent exact Gaussian trace and rational logarithmic price checks."""
from itertools import combinations
from fractions import Fraction
from math import factorial

import sympy as sp


def gaussian_trace():
    # Four full modes with noncommuting spatial and complex pairing matrices.
    n = 4
    B = sp.Matrix([[5,1,0,1],[1,4,1,0],[0,1,6,1],[1,0,1,3]])
    get = lambda i,j: sp.Integer(i+j+1)+(i+1)*sp.I if i<j else 0
    raw = sp.Matrix(n,n,get)
    A = raw-raw.T
    subsets = [tuple(i for i in range(n) if bits >> i & 1) for bits in range(2**n)]
    ann = []
    for mode in range(n):
        c = sp.zeros(2**n)
        for bits, row in enumerate(subsets):
            if mode in row:
                c[bits^(1<<mode),bits] = (-1)**row.index(mode)
        ann.append(c)
    K = -sum((A[i,j]*ann[i]*ann[j] for i,j in combinations(range(n),2)),
             sp.zeros(2**n))
    L = sp.eye(2**n)+K+K*K/2
    inverse = B.inv()
    middle = sp.zeros(2**n)
    for i, left in enumerate(subsets):
        for j, right in enumerate(subsets):
            if len(left)==len(right):
                middle[i,j]=B.det()*inverse.extract(left,right).det()
    F=L*middle*L.H
    # Inverse annihilation on the ket and inverse creation on its bra.
    assert ((sp.eye(2**n)-K+K*K/2)[:,0]-sp.eye(2**n)[:,0]).is_zero_matrix
    assert middle.inv()[0,0] == 1/B.det()
    D=sp.eye(n)+B
    doubled=D.row_join(A.H).col_join((-A).row_join(D.T))
    assert sp.expand(F.trace()**2-doubled.det()) == 0


def log_bounds(x):
    # Positive atanh series with a geometric upper bound on its remaining tail.
    assert x>=1
    y=(x-1)/(x+1)
    count=256
    partial=2*sum(y**(2*k+1)/(2*k+1) for k in range(count))
    error=2*y**(2*count+1)/((2*count+1)*(1-y*y))
    return partial,partial+error


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every identity is checked.")
    gaussian_trace()
    e=Fraction(1,2592)
    s=4-e
    upper=(3*log_bounds((5+e)**2+3)[1]+Fraction(15,2)*log_bounds(Fraction(5))[1]
           -6*log_bounds(s)[0]+log_bounds(s/(s-3))[1]-3/s)
    assert upper < Fraction(14388,1000) < Fraction(29,2)
    assert Fraction(61,4)-upper > 5-6*log_bounds(Fraction(2))[0]
    assert upper < 15
    print("Four-mode full Gaussian and empty-vacuum identities pass; exact entropy "
          "coefficient is below 14.388; H=61 N²/4 improves the 145 N² error rate.")


if __name__ == "__main__":
    main()

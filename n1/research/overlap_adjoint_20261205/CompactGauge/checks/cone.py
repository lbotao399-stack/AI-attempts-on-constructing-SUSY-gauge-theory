"""Odd moment cancellation, spin sign, invariant obstruction and extremal weights."""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from matrix import add, mul, tr, ident, scale
from shell_action import multiplicity, gamma, c, V


def moments(k):
    terms=[sum((Q((-1)**i*comb(j,i),2**j) for j in range(i,k)),Q(0))
           for i in range(k)]
    assert sum(terms)==1
    assert all(sum(v*(2*i+1)**m for i,v in enumerate(terms))==0
               for m in range(1,k,2))
    if k>1:
        assert min(terms)<0  # applying the linear combination to a lower bound is invalid
    for u in (Q(1,7),Q(3,5),Q(11,13)):
        assert sum(v*u**(2*i+1) for i,v in enumerate(terms))>=u


def planes():
    s=tr([r[2:] for r in mul(c,gamma[3])[:2]])
    spin=[mul([r[2:] for r in t[:2]],s) for t in V]
    assert spin[3]==ident(2)
    sigma=[scale(a,1j) for a in spin[:3]]
    for i,x in enumerate(sigma):
        assert tr(x)==[[z.conjugate() for z in row] for row in x]
        for j,y in enumerate(sigma):
            assert add(mul(x,y),mul(y,x))==scale(ident(2),2*(i==j))
    assert mul(*sigma)==scale(ident(2),1j)
    for d in (2,4,6,8):
        row=[multiplicity((a,d-a)) for a in range(d+1)]
        assert row==([0]*(d+1) if d<8 else [1,0,0,0,1,0,0,0,1])


def extremal():
    for k in range(1,31):
        for a in range(2*k+1):
            b=2*k-a
            p=[Q((2*j+1)*factorial(a)*factorial(b),factorial(k-j)*factorial(k+j+1))
               for j in range(abs(k-a),k+1)]
            assert all(x>0 for x in p) and sum(p)==1
    # Radial barriers for odd harmonics, four dimensions.
    assert [n*(n-1)+3*n-3 for n in (1,-3)]==[0,0]
    assert 2*(-3)+2==-4


if __name__=="__main__":
    for k in (1,2,3,6,15,30,61,120,240):
        moments(k)
    planes()
    extremal()
    print("Odd filters through 240, cone spin signs, 3 invariant types at order 8 and 960 spin pairs passed")

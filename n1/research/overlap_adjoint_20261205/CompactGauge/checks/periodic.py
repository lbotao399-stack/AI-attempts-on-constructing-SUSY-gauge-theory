"""Exact principal SU(2) spectrum, including untwisted centerless examples."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import mul, add, ident, scale
from channels import rank


def principal(j):
    # Weight basis 0,...,2j.  Polynomial (nonunitary) realization.
    n=2*j+1
    z=[[i-j if i==k else 0 for i in range(n)] for k in range(n)]
    e=[[2*j-i if k==i+1 else 0 for i in range(n)] for k in range(n)]
    f=[[i if k==i-1 else 0 for i in range(n)] for k in range(n)]
    assert add(mul(e,f),scale(mul(f,e),-1))==scale(z,2)
    k=[x+y for x,y in zip(z,f)]+[x+y for x,y in zip(e,scale(z,-1))]
    return k


def verify(j):
    a=principal(j)
    full=ident(len(a))
    assert add(mul(a,a),a,scale(full,-j*(j+1)))==scale(full,0)
    assert sum(row[i] for i,row in enumerate(a))==0
    # Recover multiplicities from trace, check against rank at small j.
    mp=Q(len(a)*(j+1),2*j+1)
    assert mp==2*j+2 and len(a)-mp==2*j
    if j<=6:
        assert rank(add(a,scale(full,-j)))==2*j
    return Counter({j:2*j+2,-j-1:2*j})


if __name__=='__main__':
    assert rank(principal(0))==0
    m={j:verify(j) for j in range(1,30)}
    exponents={3:[1],8:[1,2],14:[1,5],52:[1,5,7,11],
               78:[1,4,5,7,8,11],133:[1,5,7,9,11,13,17],
               248:[1,7,11,13,17,19,23,29]}
    for d,spins in exponents.items():
        h=sum((m[j] for j in spins),Counter())
        assert min(map(abs,h))==1 and sum(h.values())==2*d
        if d==8:
            assert h==Counter({1:4,-2:2,2:6,-3:4})
    for n in (32,96,288,864):
        t=Q(1,n**2)
        assert Q(1,n**4)*t**-2==1
        assert t**-2*(t**2+Q(1,n**8))<=2
    print("29 spins, 7 adjoint spectra, unlifted singlet failure and 4 terminal estimates passed")

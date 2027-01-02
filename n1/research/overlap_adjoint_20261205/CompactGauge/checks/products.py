"""Checks on shared color factors, current charge transpose and the local jet formula."""
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import comb, factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, ident, mul, scale, tr, parity
from channels import gamma,c,axes,planes,blade


def adj(m):
    return [[x.conjugate() for x in row] for row in tr(m)]


def charge():
    ci=scale(c,-1)
    assert scale(mul(ci,c,tr(ci)),-1)==ci
    for i in axes:
        for p in planes:
            m=mul(blade(p),gamma[i])
            assert mul(ci,tr(m),c)==scale(adj(m),-1)
    for i,j in product(axes,repeat=2):
        lhs=add(*(mul(blade(p),gamma[i],gamma[j],adj(blade(p))) for p in planes))
        assert lhs==add(scale(ident(4),8*int(i==j)),scale(mul(gamma[i],gamma[j]),-2))


def shared():
    # Exact second moment design in the 3-dimensional adjoint.
    matrices = [[[sgn[i]*x for x in ident(3)[p[i]]] for i in range(3)]
                for p in permutations(range(3)) for sgn in product((-1,1),repeat=3)
                if parity(p)*sgn[0]*sgn[1]*sgn[2]==1]
    assert len(matrices)==24
    assert add(*matrices)==scale(ident(3),0)
    for i,j,k,l in product(range(3),repeat=4):
        assert sum(u[i][j]*u[k][l] for u in matrices)==8*int(i==k)*int(j==l)
    trace=lambda m: sum(m[i][i] for i in range(len(m)))
    value=0
    for i,a in enumerate(matrices):
        for j,b in enumerate(matrices):
            def block(t):
                u=matrices[(i+2*j+t)%24]
                v=matrices[(2*i+j+3*t)%24]
                return trace(mul(u,a,v,tr(mul(u,b,v))))
            value+=block(0)*block(1)
    assert value==len(matrices)**2


def jets():
    for n in range(11):
        for r in range(n+1):
            val=sum((-1)**(n-k)*comb(n,k)*k**r for k in range(n+1))
            assert val==factorial(n)*int(n==r)
    for n in range(9):
        for k in range(n+1):
            assert sum(comb(n-k,j)*(-1)**j for j in range(n-k+1))==int(k==n)


def projection():
    for p in product(range(3),repeat=4):
        if not any(p):
            continue
        b=[[int(k==j)*p[i]-int(k==i)*p[j] for k in axes] for i,j in planes]
        pi=scale(mul(b,tr(b)),Q(1,sum(x*x for x in p)))
        assert mul(pi,pi)==pi and mul(pi,b)==b and sum(pi[i][i] for i in range(6))==3


if __name__=='__main__':
    charge()
    shared()
    jets()
    projection()
    print("Current signs, 576 paired colors, jets through order 10 and 80 nonzero curl projections.")


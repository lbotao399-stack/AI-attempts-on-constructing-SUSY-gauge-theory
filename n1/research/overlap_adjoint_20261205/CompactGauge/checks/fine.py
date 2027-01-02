"""Exact Clifford coefficients, finite axial order and cancellation of the six rows."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from channels import axes, gamma, c, planes
from matrix import add, mul, scale
from shell_action import multiplicity


def spin():
    zero=scale(c,0)
    for i,j in planes:
        blade=mul(gamma[i],gamma[j])
        s=[mul(blade,g) for g in gamma]
        t=[add(scale(gamma[j],k==i),scale(gamma[i],-(k==j))) for k in axes]
        assert add(*(mul(g,v) for g,v in zip(gamma,s)))==zero
        assert add(*(mul(g,v) for g,v in zip(gamma,t)))==scale(blade,2)
        for k in axes:
            assert add(s[k],scale(t[k],2))==mul(gamma[k],blade)
    count=0
    for chirality in [range(2),range(2,4)]:
        for i,r,s,alpha in product(axes,chirality,chirality,chirality):
            for dot in set(axes)-set(chirality):
                curl=-sum(mul(gamma[i],gamma[j])[alpha][s]*gamma[j][dot][r]
                          for j in axes if i!=j)
                mass=mul(gamma[i],scale(c,-1))[alpha][dot]*c[r][s]
                equation=(s==alpha)*gamma[i][dot][r]
                assert curl==2*mass+equation
                count+=1
    assert count==128
    assert multiplicity((1,0),(0,3))==multiplicity((1,0),(3,0))==0
    for h in range(2,100):
        assert (-2)%(2*h)!=0
        assert ((-3)%(2*h)==1)==(h==2)


def projection():
    # Use each coordinate separately as a test of a linear identity at fixed pivot.
    # (v1,v2,x1,x2,x3) on each of the six terms.
    for w2 in [(0,0,0,0,1),(1,-2,-3,7,4),(4,1,5,2,3)]:
        for h in range(30):
            w=[tuple(Q(5*i+k==h) for k in range(5)) for i in range(6)]
            w1=[a+sum(row[k] for row in w)+(k==2) for k,a in enumerate(w2)]
            def read(row):
                e=Q(row[4],w2[4])
                v1,v2,x1,x2,x3=[a-e*b for a,b in zip(row,w2)]
                assert x3==0
                return e,x1-v1,x2-v2
            q,p1,p2=read(w1)
            assert tuple(sum(col) for col in zip(*map(read,w)))==(q-1,p1-1,p2)
            assert sum(t[1]-t[2]/2 for t in map(read,w))==p1-p2/2-1
    for l in [2,3,7,26,56,248]:
        assert 4*2*l*Q(1,8*l)==1 and 2*Q(1,8*l)==Q(1,4*l)


if __name__=="__main__":
    spin()
    projection()
    print("128 spin entries, both trace projections, order-four merger and six-term identities passed")

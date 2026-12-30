"""Probe identity, contact copies, parity filters and exact site lower test."""
from fractions import Fraction as F
from itertools import product
import json

import sympy as sp


def signed():
    # Product on a pair of distinct square-zero labels. Read [theta]
    # after a scalar exponential with no theta component.
    x,y,s,t,z,u,v,w=sp.symbols("x y s t z u v w")
    S=s*x+t*y+z*x*y
    P=1+u*x+v*y+w*x*y
    A=sp.Poly((1+S+S**2/2)*P,x,y)
    first=A.coeff_monomial(x)
    second=A.coeff_monomial(y)
    joint=A.coeff_monomial(x*y)
    assert first==s+u and second==t+v
    assert sp.expand(joint-first*second)==z+w-u*v
    # A shared single variable would erase even a constant second moment.
    assert sp.expand((1+2*x)*(1+2*y)).coeff(x).coeff(y)==4
    assert sp.expand(1+4*x).coeff(x,2)==0
    return str(sp.expand(joint-first*second))


def charge():
    b,c,h=F(1,2),F(2,5),F(1,3)
    count=[0]*4
    for plus,minus,n,l,t in product(range(8),range(8),range(7),range(7),range(2)):
        charge=(plus-minus+2*t)%4
        if charge%2:
            continue
        o=plus+minus
        price=b**o*c**n*h**l
        count[charge+t]+=1
        if charge==0:
            if t:
                assert price<=b**2
            elif o+n+l and (o,n,l)!=(0,1,0):
                assert price<=b**2+c**2+h
        elif not t:
            assert price<=b**2
            if (o,n,l)!=(2,0,0):
                assert price<=b**4+b**2*(c+h)
        elif o+n+l:
            assert price<=b**2+c+h
    return count


def rank():
    # Link variations at x+1. Unit quaternions with imaginary components
    # (3/5)e_j. In the three 1j clovers only one leaf of each changes.
    # A common nonzero real clover normalization is omitted.
    a=sp.symbols("a",positive=True)
    d=sp.Rational(3,5)
    assert d**2+sp.Rational(4,5)**2==1
    Y=sp.eye(3)*d
    assert (Y*Y.T).det()==d**6
    # Use a non-coordinate polar frame for the diagonal pair sum.
    Y=sp.eye(3).row_join(sp.eye(3)*sp.Rational(3,4))
    H=sp.Rational(4,5)*Y
    assert H*H.T==sp.eye(3)
    spinJ=sp.diag(*([sp.Matrix([[0,1],[-1,0]])]*2))
    C=sp.kronecker_product(-spinJ*sp.diag(1,1,-1,-1),sp.eye(3))
    # A quaternionic pair in each test chirality. Coefficient (21) is
    # checked without modeling how a Wilson field creates the pair.
    for i in (0,6):
        f=sp.zeros(12,1)
        f[i],f[i+2]=d,sp.Rational(4,5)
        P=f*f.T+(C*f)*(C*f).T
        assert P**2==P and P.trace()==2 and P*C==C*P
        T=0
        for j,k in product(range(4),range(6)):
            v=a**2*sp.kronecker_product(sp.eye(4)[:,j],H[:,k])
            T+=a*(v.T*P*C.inv()*C*v)[0]
        assert sp.simplify(T-2*a**5)==0
    return str(T)


def powers():
    # Exponents in a after ignoring subpower costs.
    # First column at fixed r, second in T_r, then terminal a exponent.
    b,c,h,u=(F(5,2),1),(4,2),(5,2),(0,2)
    def cost(*f):
        x,y=map(sum,zip(*f))
        return [x,y,x-F(y,2)]
    def scalar(*f):
        x,y,_=cost(*f)
        assert y<=4
        return x-4
    def paired(*f):
        return cost(*f)[-1]+1
    assert [scalar(*v) for v in ((b,b),(c,),(c,c),(h,),(u,b,b))]==[1,0,4,1,1]
    assert [paired(*v) for v in ((b,b),(u,),(u,c),(u,c,c),(b,b,c),(b,b,b,b))]==[5,0,3,6,8,9]
    return {"probe_centering":int(paired(u,c)),"leading_pair":int(paired(b,b)),
            "scalar_covariance":int(scalar(c,c))}


print(json.dumps({"signed_covariance":signed(),"counts_by_charge_and_probe":charge(),
                  "test_sum":rank(),"powers":powers()},sort_keys=True,separators=(",",":")))

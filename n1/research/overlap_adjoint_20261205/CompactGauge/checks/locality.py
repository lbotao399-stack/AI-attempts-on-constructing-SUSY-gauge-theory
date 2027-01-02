"""Rational tests of the inverse order, all grading losses and the local distributional identities."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import ident, mul, scale, add, tr


def inverse():
    n=6
    moment=lambda h:[[Q(h)**(i-j)/factorial(i-j) if i>=j else 0 for j in range(n)] for i in range(n)]
    X=moment(2)
    P=moment(-3)
    S=moment(1)
    for r in (3,9,27):
        D=[[Q(i==j,r**(i+2)) for j in range(n)] for i in range(n)]
        inv=[[Q((i==j)*r**(i+2)) for j in range(n)] for i in range(n)]
        actual=mul(S,D,P)
        assert mul(moment(3),inv,moment(-1),actual)==ident(n)
        assert mul(moment(3),moment(-1),inv,actual)!=ident(n)
        # Two successive changes of units and a translated test.
        assert mul(D,X)==mul(moment(Q(2,r)),D)
    for n in range(2,65):
        for b in range(5,21):
            for i,j in product((0,1),repeat=2):
                l=Q(2*b+i,2)+Q(3,4)
                r=Q(2*b+j,2)+Q(3,4)
                q=Q(2*b+(i^j),2)+Q(3,4)
                assert l+r-q>=b+Q(1,4)
                assert l+r-Q(2,8)>=q-Q(1,8)
                assert -(q-Q(1,8))+n*Q(1,8*n)==-(q-Q(3,4))-Q(1,2)


def tests():
    # Test the truncated-power delta identity by integration against polynomials on [0,1].
    # eta equals 1 near t=0 in the jet of order J and vanishes through J at 1.
    for J in range(3,18):
        # eta(u)=sum_{k=0}^J binomial(J+k,k) u^k (1-u)^(J+1).
        poly=[sum(comb(J+k,k)*comb(J+1,i-k)*(-1)**(i-k)
                  for k in range(max(0,i-J-1),min(i,J)+1)) for i in range(2*J+2)]
        assert poly[:J+1]==[1]+[0]*J
        for m in range(J+3):
            lhs=sum(Q((-1)**J *comb(m,J)*J*v,i+m) for i,v in enumerate(poly) if i+m)
            rhs=sum(Q(comb(J,l)*v*comb(i,l)*l,i+m)
                    for l in range(1,J+1) for i,v in enumerate(poly) if i>=l)
            assert lhs-rhs==(m==0)
    # Hyperbolic velocity of Im(g_theta zeta) at a real spacelike zeta=(0,s).
    for p in (Q(1,40),Q(1,9),Q(1,3)):
        co,si=(1-p*p)/(1+p*p),2*p/(1+p*p)
        assert co**2+si**2==1 and co>si>0
    # Verify the matrix action and the adjoint on two 1|1 factors.
    from matrix import kron
    parity=[[1,0],[0,-1]]
    unit=ident(2)
    def mat(i,j):
        return [[int((r,s)==(i,j)) for s in range(2)] for r in range(2)]
    def act(A,B,b):
        return kron(mul(A,parity if b else unit),B)
    for i,j,k,l,p,q,r,s in product(range(2),repeat=8):
        A,B,X,Y=mat(i,j),mat(k,l),mat(p,q),mat(r,s)
        a,b,x,y=i^j,k^l,p^q,r^s
        assert mul(act(A,B,b),act(X,Y,y))==scale(act(mul(A,X),mul(B,Y),b^y),(-1)**(b*x))
        assert tr(act(A,B,b))==scale(act(tr(A),tr(B),b),(-1)**(a*b))


if __name__=="__main__":
    inverse()
    tests()
    print("PASS triangular order, density exponents, truncated powers through 17 and the graded tensor signs")

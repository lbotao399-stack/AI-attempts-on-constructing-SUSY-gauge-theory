"""Rational cover of all step-count and length cases in the finite heat expansion."""
from fractions import Fraction as F

n=1800
epsilon=F(1,500000)
lam=F(2,3)+epsilon
reserve=n*(3*lam/2-1)


def depths():
    powers=[]
    for k in range(n+1):
        # k jumps telescope to at most T even when k is large.
        if k>=5:
            exp=reserve-k+lam
        else:
            # There are <= k+1 first-type strings, with total n-k steps.
            triples=max(0,-(-(n-k-2*(k+1))//3))
            exp=reserve-k+lam*(4*(k+1)+4-F(triples,25))
        powers.append(exp)
    assert max(powers)<-F(7,2)
    smooth=reserve+max(lam*(F(3,2)-F(1,25))-1,lam*(3-F(1,25))-2,lam-1)
    assert smooth<-F(1,50)
    assert reserve-2<-F(199,100)
    assert -1-3*lam==-3-3*epsilon
    assert 4*F(19,25)>3+3*epsilon
    assert F(23,16)-F(199,100)<-F(1,2)
    return powers.index(max(powers)),max(powers),smooth


if __name__=='__main__':
    print('Jumps at worst bound, terminal exponent, smooth exponent:', *depths())


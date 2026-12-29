#!/usr/bin/env python3
"""Rational half-overlap two-height estimate counterexample. Abstract law, not gauge simulation."""
from fractions import Fraction as F
from itertools import combinations


def pfaffian(M):
    if not M:
        return F(1)
    return sum(((-1)**(j+1))*M[0][j]*pfaffian([[M[i][k] for k in range(len(M)) if k not in (0,j)] for i in range(len(M)) if i not in (0,j)]) for j in range(1,len(M)))


def half_circle(t):
    return 2*t/(1+t*t), (1-t*t)/(2*t)


def audit(k):
    N=k*k
    a=F(1,2**N)
    q=a/N
    r2=a/k   # delta=1/2
    c,s=half_circle(q*F(1,2**(k+1)))
    d,u=half_circle(q*F(1,2**k))
    assert 0<c<d<2*c<q and c*c*(1+s*s)==d*d*(1+u*u)==1
    pi=c*c/(q*r2)
    assert 0<pi<1
    p0=c*c*d*d
    assert pi/p0*p0+(1-pi)/p0*p0==1
    J=((0,1),(-1,0))
    # Each displayed row is r times the two indicated spectral amplitudes.
    B=[(sign,spin, (F(1),F(1)) if sign==1 else (F(1),-s/u)) for sign in (1,-1) for spin in (0,1)]
    def cut(row,j):
        sign,spin,w=row
        return sign,spin,tuple(x if i==j else F(0) for i,x in enumerate(w))
    def cov(x,y):
        ix,jx,ax=x; iy,jy,ay=y
        if ix==iy: return F(0)
        if ix==-1: return -cov(y,x)
        return r2*J[jx][jy]*sum(xx*yy*z for xx,yy,z in zip(ax,ay,(s,u)))
    def ket(rows):
        return pfaffian([[cov(x,y) for y in rows] for x in rows])
    assert all(cov(x,y)==0 for x,y in combinations(B,2))
    selected=[cut(B[0],0),cut(B[2],1),B[3],B[1]]
    exact=abs(ket(selected))
    assert exact==r2*r2*s*s
    # Empty retained component, even when both cut heights occur, is tight.
    empty=sum(abs(cov(cut(B[0],i),cut(B[3],j))) for i in range(2) for j in range(2))
    assert pi*empty==2*c/q*(c*s) # exact 2 c²*s/q
    assert pi*empty<=2*c/q
    assert q*pi*r2*s*s==1-c*c<=1
    assert pi*exact==F(k)*(1-c*c)>F(k,2)
    for m in range(2,9):
        # Deterministic pairwise bound per term, times m-1 height weights.
        assert pi*(r2/c)**m*(d/a)**(m-1)<=2**(m-1)*(c/q)*(r2/a)**(m-1)
    return float(pi*exact)

if __name__=='__main__':
    for k in (2,4,8,16,32,64):
        print('k=',k,'unweighted lower=',audit(k))
    print('PASS rational two-height exterior and moment checks; synthetic law only')

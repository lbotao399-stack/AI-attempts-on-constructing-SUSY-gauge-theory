#!/usr/bin/env python3
"""Exact finite checks for local electric transfer-pair clock and Maxwell moment.
No approximations to the interacting measure or continuum limit."""
from fractions import Fraction as F
from itertools import product
from math import factorial, comb

def clocks():
    count=0; windows=0;backcount=0
    for lam in ([F(7,8),F(3,5),F(1,3)], [F(2,3),F(2,3),F(1,5)],
                [F(1),F(99,100),F(1,2),F(1,4)]):
        n=len(lam); idx=range(n)
        # Hermitian via pair-symmetric real A, no [A,X]=0 assumption.
        A=[[F((2+i*j+min(i,j))*(-1)**(i+j),2+i+j) for i in idx] for j in idx]
        for N in (4,6,9,14):
            Z=sum(x**N for x in lam);p=[x**N/Z for x in lam]
            c=sum(p[i]*A[i][i] for i in idx); h=[[A[j][i]-c*(i==j) for i in idx] for j in idx]
            fr=[(lam[j]/lam[i],p[i]*h[j][i]**2) for i,j in product(idx,repeat=2) if lam[j]<=lam[i]]
            fw=[(r,w) for r,w in fr if r<1]
            mid=sum(p[i]*(lam[j]/lam[i])**(N//2)*h[j][i]**2 for i,j in product(idx,repeat=2))
            for t in range(N+1):
                raw=sum(lam[i]**(N-t)*lam[j]**t*h[j][i]**2/Z for i,j in product(idx,repeat=2))
                re=sum(r**t*w for r,w in fr)+sum(r**(N-t)*w for r,w in fw)
                assert raw==re
                if t<=N//2:
                    assert sum(r**(N-t)*w for r,w in fw)<=mid;backcount+=1
                for threshold in (F(1,3),F(1,2),F(4,5),F(1)):
                    weighted=sum(p[i]*h[j][i]**2 for i,j in product(idx,repeat=2)
                                  if min(lam[j]/lam[i],lam[i]/lam[j])>=threshold)
                    assert threshold**t*weighted<=raw;windows+=1
                count+=1
    return count,backcount,windows

def green():
    checks=0; pm=0
    for n,r in product(range(3,17),(F(1,11),F(1,3),F(3,7),F(9,10))):
        # Periodic images summed *exactly*, giving inverse of
        # (r+r^-1)I - right_shift - left_shift, including the impulse.
        G=[(r**t+r**(n-t))/((1-r**n)*(1/r-r)) for t in range(n)]
        for t in range(n):
            for u in range(n):
                assert (r+1/r)*G[(t-u)%n]-G[(t+1-u)%n]-G[(t-1-u)%n]==(t==u)
                checks+=1
        ks=[r,F(1,2),F(3,4)]; w=[F(2,11),F(3,11),F(1,22)]
        assert sum(w)==F(1,2)
        for t in range(n+1):
            one=sum(x*z**t for x,z in zip(w,ks))
            two=sum(w[i]*w[j]*(ks[i]*ks[j])**t for i,j in product(range(3),repeat=2))
            assert F(3,8)*two==F(3,8)*one**2
            if not t: assert F(3,8)*two==F(3,32)
            pm+=1
    return checks,pm

def simplex():
    n=0
    for a,b in product(range(10),repeat=2):
        # Direct polynomial integration vs beta identity for simplex.
        val=sum((-1)**k*F(comb(b+1,k),a+k+1) for k in range(b+2))/(b+1)
        assert val==F(factorial(a)*factorial(b),factorial(a+b+2));n+=1
        if a==b==3:
            assert val==F(1,1120) and val*F(3,8)*F(1,6)**2==F(1,107520)
    return n
if __name__=='__main__':
    c,b,w=clocks();g,m=green();s=simplex()
    print(f'PASS: {c} exact centered clocks, {b} reverse-midpoint and {w} positive-window bounds; '
          f'{g} periodic Poisson matrix-inverse entries; {m} tensor moment identities; {s} simplex integrals.')

#!/usr/bin/env python3
"""Exact rational checks of the far internal expansion and original AP bound."""
from fractions import Fraction as F
from itertools import product
from random import Random

def coth(p,q):
    return (p+q)/(2*(p-q))

def f(j,z):
    return z/(1-z)**(j+1) + (F(1,2) if j==0 else 0)

checks=0
for hi,lo in [(F(4,5),F(7,10)),(F(9,10),F(8,9)),(F(5,6),F(1,4))]:
    for p,q,k in product((hi,lo,(hi+lo)/2), (lo/2,lo/3,hi*2,hi*3),range(8)):
        if q<lo:
            u,z,sgn=1-p/hi,q/hi,1
        else:
            u,z,sgn=1-lo/p,lo/q,-1
        rho=u/(1-z)
        val=sgn*sum(u**j*f(j,z) for j in range(k+1))
        remainder=sgn*z/(1-z)*rho**(k+1)/(1-rho)
        assert val+remainder==coth(p,q)
        checks+=1

rng=Random(314)
eigs=[F(4,5),F(3,4),F(2,5),F(1,3),F(9,10),F(19,20)]
low=(0,1)
internal=((2,3),(4,5))
def symmetric(n):
    h=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            h[i][j]=h[j][i]=F(rng.randint(-7,7),11)
    return h

for rep,k,N,Q in product(range(3),range(6),(8,12,16),internal):
    H,A,J=symmetric(6),symmetric(6),symmetric(6)
    hi,lo=eigs[0],eigs[1]
    if Q[0]==2:
        u=[1-eigs[i]/hi for i in low]
        z={q:eigs[q]/hi for q in Q}
        sgn=1
    else:
        u=[1-lo/eigs[i] for i in low]
        z={q:lo/eigs[q] for q in Q}
        sgn=-1
    exact={}; trunc={}; rem={}
    for i,j in product(low,repeat=2):
        exact[i,j]=sum(coth(eigs[i],eigs[q])*H[i][q]*A[q][j]
                       +coth(eigs[j],eigs[q])*H[j][q]*A[q][i] for q in Q)
        part=lambda l,r: sgn*sum(u[l]**m*H[l][q]*f(m,z[q])*A[q][r]
                                  for m in range(k+1) for q in Q)
        tail=lambda l,r: sgn*sum(H[l][q]*A[q][r]*z[q]/(1-z[q])*
                                  (u[l]/(1-z[q]))**(k+1)/
                                  (1-u[l]/(1-z[q])) for q in Q)
        trunc[i,j]=part(i,j)+part(j,i)
        rem[i,j]=tail(i,j)+tail(j,i)
        assert exact[i,j]-trunc[i,j]==rem[i,j]
        checks+=1

    Z=sum(v**N for v in eigs)
    h=sum(eigs[i]**N * H[i][q]**2 for i in low for q in Q)/Z
    a=sum(eigs[i]**N * A[i][q]**2 for i in low for q in Q)/Z
    jnorm=max(sum(abs(J[i][j]) for j in low) for i in low)
    z0=max(z.values())
    rho=max(u)/(1-z0)
    envelope=2*jnorm*(hi/lo)**(N//2)*z0/(1-z0)*rho**(k+1)/(1-rho)
    hnorm=max(sum(abs(x) for x in row) for row in H)
    jbudget=sum(eigs[i]**N * J[j][i]**2 for i in low for j in low)/Z
    envelope_unbounded=2*hnorm*(hi/lo)**N*z0/(1-z0)*rho**(k+1)/(1-rho)
    for left in range(N+1):
        right=N-left
        for ii,jj in ((low,low),((0,),(1,)),((1,),(0,))):
            error=sum(eigs[i]**left*rem[i,j]*eigs[j]**right*J[j][i]
                      for i in ii for j in jj)/Z
            assert error**2<=envelope**2*h*a
            assert error**2<=envelope_unbounded**2*a*jbudget
            checks+=2
print(f"PASS: {checks} exact far-virtual contact and AP-pairing checks")

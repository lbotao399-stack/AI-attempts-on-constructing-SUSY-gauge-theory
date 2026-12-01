#!/usr/bin/env python3
from fractions import Fraction as F

checks=0
for n in range(4,81,2):
    t=(F(1),F(1,2),1-F(1,n),F(1,2))
    Z=sum(x**n for x in t)
    W=[[F(0) for _ in t] for _ in t]
    B=[[F(0) for _ in t] for _ in t]
    for i,j,x in [(0,2,F(3,5)),(0,3,F(4,5)),(1,2,-F(4,5)),(1,3,F(3,5))]:
        W[i][j]=W[j][i]=x
    B[0][2]=B[2][0]=1
    def corr(A,u):
        return sum(t[i]**(n-u)*t[j]**u*A[i][j]**2 for i in range(4) for j in range(4))/Z
    assert corr(W,0)==1
    assert 1-corr(W,1)>=F(1,20) and corr(W,n//2)>=F(9,100)
    p=corr(B,0)
    ov=sum(t[i]**n*B[i][j]*W[j][i] for i in range(4) for j in range(4))/Z
    assert ov==F(3,5)*p>=F(3,20)
    assert p<=1 and n*(p-corr(B,1))<=1
    checks+=4
    for A in (W,B):
        comm=sum((t[i]**(n-1)-t[j]**(n-1))*(t[i]-t[j])*A[i][j]**2
                 for i in range(4) for j in range(4))/(2*Z)
        assert comm==corr(A,0)-corr(A,1)
        for u in (0,1,n//2,n-1,n):
            out=F(0)
            for i in range(4):
                for j in range(4):
                    h,l=max(t[i],t[j]),min(t[i],t[j])
                    q=l/h
                    out+=(h**n+l**n)*A[i][j]**2*(q**u+q**(n-u))/(1+q**n)/(2*Z)
            assert out==corr(A,u)
            checks+=1
        checks+=1
print(f"PASS: {checks} exact AP cross-witness and spectral checks")

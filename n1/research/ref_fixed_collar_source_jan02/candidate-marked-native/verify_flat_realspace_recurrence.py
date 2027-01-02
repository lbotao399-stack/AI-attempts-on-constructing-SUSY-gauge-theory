"""Independent finite-support real-space expansion (no spectral transform).
Use H2=2H, Sbar=1024 I-H2², K2=2K, Dbar=-(H2 K2+K2 H2).
All entries Gaussian integers, including every intermediate sum (k<=2).
The common fixed color ad factor is stripped; transpose of this factor is -ad.
"""
import numpy as np
from itertools import product
exec(open('verify_flat_constant_fierz.py').read().split('checks=0')[0])
g=[np.asarray(x,dtype=complex) for x in g]
C=np.asarray(C,dtype=complex)
G=np.diag([1,1,-1,-1]); I4=np.eye(4,dtype=complex)
zero=(0,)*4
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
e=[tuple(int(j==i) for j in range(4)) for i in range(4)]
def put(d,k,v):
    if np.any(v):d[k]=d.get(k,0)+v
def clean(d):return {k:m for k,m in d.items() if np.any(m)}
def plus(A,B,sign=1):
    d={k:m.copy() for k,m in A.items()}
    for k,m in B.items():put(d,k,sign*m)
    return clean(d)
def conv(A,B):
    d={}
    for a,m in A.items():
        for b,n in B.items():put(d,add(a,b),m@n)
    return clean(d)
def left(A,B): # translation * anchored
    d={}
    for a,m in A.items():
        for (p,q),n in B.items():put(d,(add(p,neg(a)),q),m@n)
    return clean(d)
def right(A,B): # anchored * translation
    d={}
    for (p,q),m in A.items():
        for b,n in B.items():put(d,(p,add(q,b)),m@n)
    return clean(d)
def total(A):return sum(A.values(),np.zeros((4,4),complex))
def mom(A,side,j):
    return sum((pq[side][j]*v for pq,v in A.items()),np.zeros((4,4),complex))
def eq(A,B):
    assert np.array_equal(A,B),(A,B)
H={zero:6*G}
for i in range(4):
    H[e[i]]=G@(-I4+g[i]); H[neg(e[i])]=G@(-I4-g[i])
Sbar=plus({zero:1024*I4},conv(H,H),-1)
powers=[{zero:I4},Sbar,conv(Sbar,Sbar)]
eq(total(Sbar),1020*I4)
for j in range(4):
    eq(sum(d[j]*v for d,v in Sbar.items()),np.zeros((4,4)))
checks=5
for mu in range(4):
    K={(zero,e[mu]):G@(-I4+g[mu]),(e[mu],zero):G@(I4+g[mu])}
    DS={k:-v for k,v in plus(left(H,K),right(K,H)).items()}
    eq(total(DS),np.zeros((4,4)));checks+=1
    for j in range(4):
        d=int(j==mu)
        eq(mom(DS,0,j),-4*(g[j]@g[mu]-d*I4))
        eq(mom(DS,1,j),4*(g[mu]@g[j]-d*I4));checks+=2
    for k in range(3):
        A=right(K,powers[k])
        for l in range(k):
            A=plus(A,left(H,right(left(powers[l],DS),powers[k-1-l])))
        # All denominators omitted; integer Gaussian independent recurrence.
        scale=1020**k
        eq(total(A),scale*2*G@g[mu]);checks+=1
        for j in range(4):
            d=int(j==mu)
            KL=d*G@(I4+g[mu]);KR=d*G@(-I4+g[mu])
            DL=-4*(g[j]@g[mu]-d*I4);DR=4*(g[mu]@g[j]-d*I4)
            correction=2*k*1020**(k-1) if k else 0
            eq(mom(A,0,j),scale*KL-correction*G@DL)
            eq(mom(A,1,j),scale*KR-correction*G@DR);checks+=2
            assert all(np.max(np.abs(v))<2**50 and np.array_equal(v.real,np.rint(v.real)) and np.array_equal(v.imag,np.rint(v.imag)) for v in A.values())
        print('mu',mu,'k',k,'anchored blocks',len(A))
print('PASS',checks,'independent exact spatial recurrence/moment identities.')

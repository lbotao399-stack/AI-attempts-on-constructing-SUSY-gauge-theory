#!/usr/bin/env python3
"""Exact limiting signs at m=-1/2592; optional numerical AP residue replay."""
from fractions import Fraction as Q
from math import atan, log, sqrt
import sys

def add(a,b): return a[0]+b[0],a[1]+b[1]
def scaled(r,a): return r*a[0],r*a[1]
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def inv(a):
    s=a[0]*a[0]+a[1]*a[1]
    return a[0]/s,-a[1]/s

def lg(x):
    y=(x-1)/(x+1)
    n=96
    v=2*sum(y**(2*j+1)/(2*j+1) for j in range(n))
    return v, v+2*y**(2*n+1)/((2*n+1)*(1-y*y))

def at(x):
    n=8
    v=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    return v,v+x**(2*n+1)/(2*n+1)

x=Q(1,2592)
def sp(a):
    a1,a2=3*a/2,a/2
    a,b,c=-x+a2,-x+a1,-x+a1+a2
    d1,d2=2*a1-a1*a1,2*a2-a2*a2
    return a,b,c,d1,d2
def pole(a):
    u,v,w,d1,d2=sp(a)
    return u*v*w + u*d1 + v*d2
assert pole(x)==-x*x+3*x**3/4<0
assert pole(3*x/2)==3*x*x/4-x**3/16>0
l,u=x,3*x/2
for _ in range(48):
    a=(l+u)/2
    if pole(a)<0:l=a
    else:u=a
a=(l+u)/2
m1,m2,m3,z1,z2=sp(a)
assert m1<0<m2 and m3>0
# k^2=(2b1b2/(1+b1^2+b2^2))^2; a numerical approximation just for replay.
L=1+z2/(m1*m1)+z1/(m2*m2)
assert 4*z1*z2/(m1*m1*m2*m2*L*L)>Q(16,81)
T=Q(1,1000)
# r=6 arctan(T), so e^(-ir/3)=(1-T^2-2iT)/(1+T^2).
r_lo,r_hi=[6*v for v in at(T)]
assert r_hi<Q(1,100) and 2*r_hi<Q(4,9)
sh=((1-T*T)/(1+T*T),-2*T/(1+T*T))
for z,sgn in [(Q(4,3),1),(Q(16),-1)]:
    c=Dq=Dr=Jq=(Q(0),Q(0))
    for eps in (1,-1):
        for v in (1,-1):
            X=z**eps*sh[0],z**eps*v*sh[1]
            f=mul(X,inv(add((Q(1),Q(0)),mul(mul(X,X),X))))
            c=add(c,f)
            Dq=add(Dq,scaled(eps,f))
            Dr=add(Dr,mul((Q(0),Q(-v)),f))
            Jq=add(Jq,mul((Q(0),Q(eps*v)),f))
    assert all(z[1]==0 for z in (c,Dq,Dr,Jq))
    assert c[0]>0
    for q0 in lg(z):
        for rr in (r_lo,r_hi):
            D=3*q0*Dq[0]+rr*Dr[0]
            J=3*q0*Jq[0]+rr*c[0]
            assert D<0 and J*sgn>0
    print(f"z={z}: exact pole/limit signs passed (c2 > 0, Dc2 < 0, P sign {sgn:+d})")

if "--numerical" in sys.argv:
    import numpy as np
    I2=np.eye(2,dtype=complex); O=np.zeros_like(I2)
    sig=[np.array(h,complex) for h in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
    g=[np.block([[O,I2],[I2,O]])]+[np.block([[O,1j*h],[-1j*h,O]]) for h in sig]
    Gamma=g[0]; F=g[1]@g[2]; G=F@g[3]; I4=np.eye(4)
    S=np.zeros((12,12),complex)
    for i in range(3): S[4*i:4*i+4,4*i:4*i+4]=g[i+1]
    J3=np.array([[0.,-1,0],[1,0,0],[0,0,0]])
    Pperp=np.diag([1.,1.,0.]); I3=np.eye(3)
    d1,d2=sqrt(z1),sqrt(z2)
    k=-2*d1*d2/float(m1*m2*L)
    r=6*atan(float(T))
    Bstar=float(z1*z2/(4*L))
    for N in (3*2**18,3*2**22,3*2**26):
        for z,sign in ((4/3,1),(16,-1)):
            q=3*log(z); d0=r/(k*N); d3=q/(k*N)
            a0=d0*d0/(1+sqrt(1-d0*d0))
            a3=d3*d3/(1+sqrt(1-d3*d3))
            h=d0*float(m3)/(d1*d2)
            M=np.diag([float(m1)+a3,float(m2)+a3,float(m3)])
            K=np.array([[0,d3,d2],[d3,0,d1],[d2,d1,0]])
            AB=np.hstack([f*G/2 for f in (d2*d3,d1*d3,d1*d2)])
            AT=np.hstack([d0*d2*F/2,d0*d1*F/2,np.zeros((4,4),complex)])
            AX=AB+Gamma@AT
            out=np.zeros(6,complex)
            for s in (1,-1):
                for unit in np.exp(2j*np.pi*(np.arange(96)+.5)/96):
                    dz=.15*unit/N; zz=s*q/N+dz
                    v=zz*(2+zz)/(2*(1+zz))
                    w=-zz**2/(2*(1+zz))
                    Dtw=np.kron(w*I3-v*d0*J3+(1-w)*a0*Pperp,I4)
                    Dtw+=np.kron(v*I3+(1-w)*d0*J3-v*a0*Pperp,Gamma)
                    D=np.kron(M,I4)+np.kron(K,G)+S@Dtw@S
                    con=np.linalg.solve(D,AX.conj().T)
                    C,Tu=AX@con,AT@con
                    u=np.log1p(zz)
                    wt=np.exp((N//3-1)*u)/(1+np.exp(N*u))*dz/96
                    out+=wt*np.array([np.trace(C),np.trace(Gamma@C),N*v*np.trace(C),
                        N*v*np.trace(Gamma@C),N*v*np.trace(Tu)/h,N*v*np.trace(Gamma@Tu)/h])
            c1,c2,dc1,dc2,t1,t2=(out/Bstar).real
            P=t1*dc1-t2*dc2
            assert c2>0 and dc2<0 and P*sign>0
            print(f'N={N} z={z:.8f} c2/B={c2:+.7g} N Dc2/B={dc2:+.7g} N tau2/(Bh)={t2:+.7g} scaled P={P:+.7g}')

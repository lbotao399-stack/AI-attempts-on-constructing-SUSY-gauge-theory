"""Numerical replay of analytic full spatial-zero AP contour (not full Haar)."""
import numpy as np
from math import cosh, sinh, log, sqrt

G=1j*np.array([[0,1],[1,0]],complex)
Gamma=np.diag([1.,-1.])
I=np.eye(6,dtype=complex)
alpha=4.
q=alpha*sqrt(3)/2
B=0.01 # A small fixed b puts these runnable N inside the narrow Wilson cap.
H=lambda s: cosh((.5-s)*q)/cosh(q/2)
Hp=lambda s: -q*sinh((.5-s)*q)/cosh(q/2)
print('N                c2/B*       N D c2/B*      c1/B*        N D c1/B*     NW/B*²    midpoint/t')
for k in [14,18,22,26,30]:
    N=3*2**k; x=B/(4*log(N)); m=-x
    assert 0<x<1/2592
    def coeff(a):
        a1,a2=1.5*a,.5*a
        d1,d2=sqrt(2*a1-a1*a1),sqrt(2*a2-a2*a2)
        return m+a2,m+a1,m+a1+a2,d1,d2
    def equation(a):
        m1,m2,m3,d1,d2=coeff(a)
        return m1*m2*m3+m1*d1*d1+m2*d2*d2
    lo,hi=.75*x,1.75*x
    assert equation(lo)<0<equation(hi)
    for _ in range(70):
        a=(lo+hi)/2
        if equation(a)<0: lo=a
        else: hi=a
    a=(lo+hi)/2
    m1,m2,m3,d1,d2=coeff(a)
    d3=alpha/N
    a3=d3*d3/(1+sqrt(1-d3*d3))
    M=np.diag([m1+a3,m2+a3,m3]).astype(complex)
    K=np.array([[0,d3,d2],[d3,0,d1],[d2,d1,0]],complex)
    Fs=np.array([d2*d3,d1*d3,d1*d2])/2
    row=np.hstack([f*G for f in Fs])
    L=1+d2*d2/m1**2+d1*d1/m2**2
    Bs=Fs[-1]**2/L
    Bs0=np.kron(M,Gamma)+np.kron(K,Gamma@G)
    def receipt(t,nodes):
        out=np.zeros(4,complex)
        for center in [q,-q]:
            for w in np.exp(2j*np.pi*(np.arange(nodes)+.5)/nodes):
                dz=(q/4)*w/N; zz=center/N+dz
                v=zz*(2+zz)/(2*(1+zz))
                w0=-(zz**2)/(2*(1+zz))
                BB=Bs0+np.kron(np.eye(3)*w0,Gamma)-v*I
                block=-row@np.linalg.solve(BB,row.conj().T)
                logz=np.log1p(zz)
                wt=np.exp((t-1)*logz)/(1+np.exp(N*logz))*dz/nodes
                c2,c1=2*np.trace(block),2*np.trace(Gamma@block)
                out+=wt*np.array([c2,N*v*c2,c1,N*v*c1])
        return (out/Bs).real
    y=receipt(N//3,64); yf=receipt(N//3,128)
    assert np.linalg.norm(y-yf)<2e-7
    mid=receipt(N//2,64)[0]
    c2,dc2,c1,dc1=y
    w=c1*dc1-c2*dc2
    print(f'{N:<13d} {c2:12.8f} {dc2:14.8f} {c1:+12.4e} {dc1:+12.4e} {w:11.7f} {mid/c2:12.8f}')
    assert w>0 and mid/c2<1
print(f'analytic leading limits {2*H(1/3):.8f}, {2*Hp(1/3):.8f}, 0, 0, {-4*H(1/3)*Hp(1/3):.7f}, {1/cosh(q/6):.8f}')
print('Electric mark identically zero on every time-space plaquette; no Haar integral or integrated score assertion.')

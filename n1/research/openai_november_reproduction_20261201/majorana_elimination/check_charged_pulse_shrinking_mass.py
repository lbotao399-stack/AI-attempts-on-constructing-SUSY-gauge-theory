"""Charged-pulse shrinking-window Gaussian and exact spin fixture."""
from math import pi
import numpy as np

s1=np.array([[0,1],[1,0]],dtype=complex)
s2=np.array([[0,-1j],[1j,0]],dtype=complex)
s3=np.diag([1,-1])
i2=np.eye(2,dtype=complex)
id4=np.eye(4,dtype=complex)
g0=np.kron(s3,i2)
g1=np.kron(s1,s1)
for sgn in (-1,1):
    direct=(sgn*id4+g0)/2
    reverse=(sgn*id4-g0)/2
    assert -2*np.trace(direct@(1j*g1)@reverse@(1j*g1)) == 4

def gaussian_sum(N,m):
    a=1+m; E=abs(np.log1p(m))
    # Positive stable identity for cosh(w)-cosh(E), validated termwise.
    # A=a+k, and 2A(cosh(w)-cosh(E))=(A-a)*(A-1/a)+d(p).
    lim=int(np.ceil(4*np.sqrt(N*E)))+1
    ix=np.arange(-lim,lim+1)
    p=(2*pi/N)*ix
    q=1-np.cos(p)
    s=np.sin(p)**2
    k=q[:,None,None]+q[None,:,None]+q[None,None,:]
    sin=s[:,None,None]+s[None,:,None]+s[None,None,:]
    delta=(k*(a+k-1/a)+sin)/(2*(a+k))
    w=2*np.arcsinh(np.sqrt(np.sinh(E/2)**2+delta/2))
    d=N/3-3
    return np.exp(-2*d*(w-E)).sum()/(N*E)**1.5
target=(3/(4*pi))**1.5
for N in (900000,2100000,4800000):
    m=-0.003/np.log(N)
    assert abs(m)<1/2592
    val=gaussian_sum(N,m)
    assert abs(val/target-1)<0.035, (N,val,target)
    print(f"N={N}: scaled Gaussian sum {val:.8f} versus limit {target:.8f}")
print("2 exact spin traces and 3 moving Gaussian quadratures passed")

"""Exact mixed spin response, adjoint link and fundamental Haar variation."""
import sympy as s
from itertools import product
from mixing import gamma, chi, C
from finite import col, np, su3, close

I=s.eye(4)
vectors=[]
for p,n in product(range(2),range(2,4)):
    x,y=I[:,p],I[:,n]
    v=s.Matrix([(x.T*C*g*y)[0] for g in gamma])
    vectors.append(v)
    V=sum((a*g for a,g in zip(v,gamma)),s.zeros(4))
    assert x*y.T*C+y*x.T*C==V/2
    for r in range(4):
        g=gamma[r]
        assert sum((g*h*V*h for h in gamma if h!=g),s.zeros(4)) == -4*v[r]*I+V*g
        assert sum((g*h*g*chi*h for h in gamma if h!=g),s.zeros(4)) == 3*chi
        L=C*g*x*y.T*C*g
        assert (L+L.T)/2 == C*(2*v[r]*g-V)/4
assert s.Matrix.hstack(*vectors).rank()==4
T=-1j*col
def tangent_coords(U):
    F=(U-U.conj().T)/8
    F-=np.eye(3)*np.trace(F)/3
    return -2*np.einsum('aij,ji->a',T,F).real
def Ad(U):
    return -2*np.einsum('aij,bji->ab',T,U@T@U.conj().T).real
for _ in range(12):
    U,M,N=su3(1),su3(.7),su3(.3)
    def mark(U):
        # Adjacent plaquettes U M (behind) and N U* (ahead) at x.
        # At y use the very same oriented loops cyclically rebased.
        return (tangent_coords(U@M)+tangent_coords(N@U.conj().T)
             +Ad(U)@(tangent_coords(M@U)+tangent_coords(U.conj().T@N)))/2
    dt=1.e-5
    div=0.
    for i,t in enumerate(T):
        d,B=np.linalg.eigh(1j*t)
        E=(B*np.exp(-1j*dt*d))@B.conj().T
        div+=(mark(E@U)[i]-mark(E.conj().T@U)[i])/(2*dt)
    close(div,2*np.trace(U@M-N@U.conj().T).real/3,2e-9)
print("stress: four independent Weyl dyads, profile term 3 Gamma, 12 Haar divergences")

"""Open adjoint response, alternating pairs and trace cancellation."""
import numpy as np
from finite import chir, gamma, spin_j, eye, col, close

C = -spin_j @ chir
pp, pm = [(eye(4)+s*chir)/2 for s in [1, -1]]
pairs = [C@pp, C@pm]+[C@g@chir for g in gamma]
assert np.linalg.matrix_rank(np.reshape(pairs,(6,16))) == 6
phase = np.cos(np.pi/3)*eye(4)+1j*np.sin(np.pi/3)*chir
for b, q in zip(pairs,[2,-2,0,0,0,0]):
    close(b,-b.T)
    close(phase.T @ b @ phase,np.exp(1j*np.pi*q/3)*b)
assert abs(np.exp(2j*np.pi/3)-np.exp(-2j*np.pi/3)) > 1

T = [2*np.sqrt(6)*np.einsum("aij,bji->ab",col,x@col-col@x)
     for x in col]
for t in T:
    close(t,t.conj().T)
casimir = sum(t @ t for t in T)
close(casimir,18*eye(8))
ax = .5j*gamma[0]@chir
def sandwich(m):
    return np.kron(sum(g@m@g for g in gamma)/4,casimir)

rng = np.random.default_rng(399)
def value(b,d,w):
    return np.trace(np.kron(np.linalg.inv(b),eye(8)) @ d
                    + 2j*np.kron(gamma[0],eye(8)) @ w)/32
for _ in range(10):
    mean = 0
    for k in np.linalg.qr(rng.normal(size=(4,4)))[0]:
        sl = np.einsum("i,ijk->jk",k,gamma)
        inv = -2j*sl
        momentum = -inv @ (.5j*gamma[0]) @ inv
        mass = -inv @ inv
        axial = -inv @ ax @ inv
        close(axial,-momentum@chir)
        w = sandwich(momentum)
        v = value(eye(4),sandwich(mass),w)
        close(v,18*(2+4*k[0]**2))
        close(value(ax,sandwich(axial),w),0)
        mean += v/4
    close(mean*2*np.pi**2/(2*np.pi)**4,27/(4*np.pi**2))
    U,V = rng.normal(size=(2,32,32))+1j*rng.normal(size=(2,32,32))
    def change(b):
        m = np.kron(b,eye(8))
        return -m@U-V@m
    for b in (eye(4),ax):
        w = change(.5j*gamma[0])
        close(value(b,change(b),w),0)
        close(value(b,np.kron(b,eye(8)),0*w),1)
print("SU(3) six pairs, open Casimir 18, mass 27/(4 pi^2), axial 0 and external cancellation OK")

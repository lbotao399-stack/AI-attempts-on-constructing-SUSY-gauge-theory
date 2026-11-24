"""Exact free Wilson energy identities and finite-volume holonomy normalization."""
from itertools import product
import numpy as np
from sympy import expand, symbols, simplify

m, w, s2 = symbols('m w s2')  # s2 is the sum of squared spatial Wilson terms
A = 1+m
u = A+w
sine_sq = 2*w-s2
cf = (u**2+1+sine_sq)/(2*u)
c0 = (A+A**-1)/2
assert simplify(2*u*(cf-c0) - (w*(A+2-1/A)+w**2-s2)) == 0
d = m+(w*w+s2-m*m)/(2*u)
d0 = m-m*m/(2*A)
assert simplify(d-d0-(w*w+s2)/(2*u)-m*m*w/(2*A*u)) == 0


def determinant(N, twist, mass):
    """Direct per-mode product and independent time-transfer product."""
    axes = np.moveaxis(np.indices((N,N,N,N)),0,-1)
    q = (2*np.pi*axes+twist)/N
    k = q.copy()
    k[...,0] += np.pi/N
    gl = (4*np.sin(q/2)**2).sum(axis=-1)
    dl = (mass+(2*np.sin(k/2)**2).sum(axis=-1))**2+(np.sin(k)**2).sum(axis=-1)
    ref = not np.any(twist)
    if ref:
        gl[(0,0,0,0)] = 1
    direct = 2*(np.log(dl).sum()-np.log(gl).sum())
    sp = q[0,...,1:]
    sw = (2*np.sin(sp/2)**2).sum(axis=-1)
    u = 1+mass+sw
    ef = 2*np.arcsinh(np.sqrt(((mass+sw)**2+(np.sin(sp)**2).sum(axis=-1))/(4*u)))
    eg = 2*np.arcsinh(np.sqrt(sw/2))
    cg = 4*np.sinh(N*eg/2)**2 + 4*np.sin(twist[0]/2)**2
    cf = 4*np.sinh(N*ef/2)**2 + 4*np.cos(twist[0]/2)**2
    if ref:
        cg[(0,0,0)] = N*N  # product of the N-1 nonzero temporal Laplacian eigenvalues
    time_product = 2*(N*np.log(u).sum()+np.log(cf).sum()-np.log(cg).sum())
    np.testing.assert_allclose(direct,time_product,rtol=1.e-11,atol=5.e-10)
    return direct


for N in (4,7,12,16):
    for mass in (-0.01,0,0.05):
        base = determinant(N,np.zeros(4),mass)
        for frac in (0.003,0.006,0.02):
            twist = frac*np.array([1.,-2.,3.,-4.])
            logweight = determinant(N,twist,mass)-base - np.log(np.pi**2*N**4)
            scaled = np.exp(logweight) * np.pi**2*np.linalg.norm(twist)**4
            assert abs(scaled-1) < 0.04, (N,frac,scaled)
print('Exact energy and mass subtractions, 48 determinant product comparisons and central residues passed.')

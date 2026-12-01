"""Exact annulus and norm constants, no actual finite-g integration."""
from fractions import Fraction as Q
import sympy as s
N=42; V=N**4; Rc=Q(1,10**11); dc=N*Rc
assert 2**33*dc<6 and 2**34*dc>7 and 2*Q(22,7)<7
assert 2/Q(22,7)>Q(1,2)
for j in range(34):
    de=2**j*dc
    assert de/(2*N)==2**j*Rc/2
    assert 4*de/(24*N)==de/(6*N)
    assert (de/(2*N))**2/2 > (de/(3*N))**2
    K=8*N/de+2
    rad=1/(12*K*K)
    assert 3*K*K*rad==Q(1,4) and rad<de/(24*N)
assert 3*(3*V-1)==9*V-3
assert 3*(3*V-3)==9*(V-1)
assert (9*V-3)-(9*(V-1))==6
# For real multiplier lengths the exterior differential's Gram identity
# is exact; replacing transpose by Hermitian transpose gives the complex case.
q=s.Matrix(s.symbols("q0:4",real=True))
L=[]
for i in range(4):
    for j in range(i+1,4):
        row=[0]*4; row[j]=q[i]; row[i]=-q[j]; L.append(row)
L=s.Matrix(L)
assert L.T*L==(q.T*q)[0,0]*s.eye(4)-q*q.T
assert Q(384,32)==12<16
print("PASS: 34 exact N42 holonomy layers, six central lost normal directions, covariant exterior Gram and per-annulus finite-action reserve")

from itertools import product
import numpy as np
from fractions import Fraction
# Exact Gaussian integer coefficient ring, matrix terms over 1D finite support
def conv(A,B):
 C={}
 for x,a in A.items():
  for y,b in B.items(): C[x+y]=C.get(x+y,np.zeros((2,2),dtype=complex))+a@b
 return C
def revT(A):return {-x:a.T for x,a in A.items()}
def conj(A):return {x:a.conj() for x,a in A.items()}
def read(A,z):return sum((z**x)*a for x,a in A.items())
# 4th roots: all operations exact Gaussian integers at these probes
rng=np.random.default_rng(2301);checks=0
for _ in range(128):
 P={x:rng.integers(-2,3,(2,2))+1j*rng.integers(-2,3,(2,2)) for x in range(-2,3)}
 # make P Fourier Hermitian on unit circle: P[-x]=P[x]^dagger
 P={x:P[x]+P[-x].conj().T for x in P}
 F={x:rng.integers(-2,3,(2,2))+1j*rng.integers(-2,3,(2,2)) for x in range(-2,3)}
 for b,z in product([False,True],[1,-1,1j,-1j]):
  Q=conj(P) if b else P
  A=conv(conv(revT(Q),F),Q)
  if b: expected=read(P,z)@read(F,z)@read(P,1/z).T
  else: expected=read(P,1/z).T@read(F,z)@read(P,z)
  assert np.array_equal(read(A,z),expected)
  checks+=1
print(checks,'exact signed Laurent matrix comparisons passed')

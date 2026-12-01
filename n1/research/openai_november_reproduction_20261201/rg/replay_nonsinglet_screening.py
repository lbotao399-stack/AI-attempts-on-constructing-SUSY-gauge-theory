"""Exact Fock character, genuine adjoint corner and projection arithmetic."""
from collections import Counter
from itertools import product
import sympy as s
from fractions import Fraction as F
weights=lambda j:Counter(range(-j,j+1))
f=Counter()
for ns in product((0,1),repeat=6):
    f[sum(n*w for n,w in zip(ns,(-1,0,1,-1,0,1)))]+=1
assert f=={w:8*weights(0)[w]+12*weights(1)[w]+4*weights(2)[w]
           for w in range(-2,3)}
assert sum(f.values())==64
I=s.I
sigma=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
samples=[(F(3,5),F(4,5),0,0), (F(1,2),F(1,2),F(1,2),F(1,2)),
         (F(5,13),0,F(12,13),0), (F(1,3),F(2,3),F(2,3),0)]
for a,w1,w2,w3 in samples:
    w=s.Matrix([w1,w2,w3]);wv=(w.T*w)[0]
    assert a*a+wv==1
    u=a*s.eye(2)+I*sum((x*sig for x,sig in zip(w,sigma)),s.zeros(2))
    Ad=s.Matrix(3,3,lambda i,j:s.expand(s.trace(sigma[i]*u*sigma[j]*u.H)/2))
    axis=s.Matrix([[0,-w[2],w[1]],[w[2],0,-w[0]],[-w[1],w[0],0]])
    assert (Ad-Ad.T)/2==-2*a*axis
    assert (Ad+Ad.T)/2-s.trace(Ad)*s.eye(3)/3==2*(w*w.T-wv*s.eye(3)/3)
    assert s.trace(Ad)==3*a*a-wv
assert F(999,1000)**2 * F(3999,1000)**2 > 15
print("64 local Fock weights, exact V0/V1/V2 multiplicities, 4 literal SU(2) plaquette corner decompositions, 1 screened tail invoice")

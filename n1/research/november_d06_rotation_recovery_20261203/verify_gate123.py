"""Finite exact R123 gate checks. Tested identities do not replace a uniform Wilson proof."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from pathlib import Path
import hashlib
def sha(p):
    data=p.read_bytes()
    return hashlib.sha1(b"blob "+str(len(data)).encode()+bytes([0])+data).hexdigest()
deps={"jsharp122.md":"962be0f7cb2ce90a5e599b1fa0300e14dcc9ffd0",
      "polar122.md":"0bd69f540d55eb608aeaf3bc8b4e3733a8fcb72a",
      "cofacial122.md":"17e34aa8ef498256676aca8958c1bd5f21cf2f64",
      "tilt122.md":"2f05a81153729052f078636cbe3f24ff5922a8e5",
      "temporal122.md":"10432944961d05af15cff8e53dbaf5e445a4510c"}
# Portable: published packet is flat; author workspace keeps prior rounds in siblings.
here=Path(__file__).resolve().parent
for name,d in deps.items():
    p=here/name
    if not p.exists(): p=here.parent/"r122_research"/name
    assert sha(p)==d, name

def exp_upper(x,n):
    assert 0<=x<n+2
    s=sum(x**i/factorial(i) for i in range(n+1))
    return s+(x**(n+1)/factorial(n+1))/(1-x/(n+2))
q,a=F(99,100),F(199,200)
proj=sum(F(comb(2*k,k),4**k)*F(2*k+3,3*(2*k+1))*q**(2*k) for k in range(121))
uniform=sum(F(comb(2*k,k),4**k)*F(2*k+3,3*(2*k+1)**2)*q**(2*k) for k in range(121))
assert uniform+(F(7,2)-proj)/243 < sum(F(187,1000)**k/factorial(k) for k in range(4))
g=F(1,2)*F(11,10)*F(101,100)**2
assert a*q - 4*g*F(43,100)> F(1,50)
assert F(301,100)*exp_upper(F(188,1000),10) < F(365,100)
assert exp_upper(F(1),12)<F(272,100)
assert F(1,2)*11*16*F(104,100)**2+64<160
assert 2*F(365,100)*F(272,100)/20<F(994,1000)
assert 400*F(223,100)*F(1,10**6)<F(3,100)**2
assert F(20,700)<F(3,100)
assert (160*400+8*20)*F(5,10**6)<F(321,1000)
assert F(7,10)*exp_upper(F(1,3),12)<1
assert 8*2*F(5,10**6)+F(3,4)*F(5,10**6)**2<F(3,10*700)
assert sum(F(2)**k/factorial(k) for k in range(6))>F(347,50)
assert F(7,10)*exp_upper(F(3,10),12)<1
# Arbitrary finite per-face independence pattern, integral dominated AFTER discarding
# indicator. Test the exact Finner inequality on a binary product integration with
# four-overlap and for multiple tilted per-edge mark counts (no field independence).
from functools import reduce
from operator import mul
def prod(xs):return reduce(mul,xs,1)
faces=[(0,1,2,3),(0,2,4),(1,2,4),(0,1,4),(0,3,4)]
states=list(product([0,1],repeat=5))
nf=0
for seed in range(13):
    pars=[F(2+(seed+i)%5,9) for i in range(5)]
    pesos=[prod(p if b else 1-p for p,b in zip(pars,s)) for s in states]
    for scale in range(1,5):
        fun=[[1+F(scale+sum((e+1)*s[e] for e in face),3+((seed+j)%4))
              for j,face in enumerate(faces)] for s in states]
        lhs=sum(w*prod(f) for w,f in zip(pesos,fun))**4
        rhs=prod(sum(w*f[j]**4 for w,f in zip(pesos,fun)) for j in range(len(faces)))
        assert lhs<=rhs; nf+=1
# Numerical quadrature is not used: the positive tail integration bound at every
# real r follows from one affine endpoint. Sample only for regression.
for j in range(1001):
    r=F(43*j,100000)
    assert 4*g*r*r-a*q*r <= -r/50
# Exact positive-term multiplicity under the factorial majorant.
for h in range(1,501):
    assert h**h < factorial(h)*F(272,100)**h
print("R123 gate PASS: 5 immutable input blobs; 121-term true uniform projection guard; 52 independently weighted four-overlap Finner fixtures; 1001 tail-rate and 500 multiplicity checks; strict radius, shell, truncation and squared residual guards.")

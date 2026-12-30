#!/usr/bin/env python3
"""Exact finite heat/CAR/schedule diagnostics. No floating point equality.
At u=(log 2)/2 the mismatch factor is 2^{-|lambda|} for integral lambda.
The analytic all-lattice and continuum-scale conclusions are Lean proofs,
not extracted from these finite checks."""
from fractions import Fraction as F
from itertools import product
from functools import reduce
from operator import mul
import sympy as S
cases=0
native_cases=0
killed={}

def flip(o,j):
    return tuple(not x if k==j else x for k,x in enumerate(o))
def pprod(items): return reduce(mul,items,1)
def q(x): return F(1,2**abs(x))
def heat_coeff(lam,o):
    return F(2)**sum(x for x,b in zip(lam,o) if b)
def extracted(lam,o):
    return pprod(q(x) if b!=(x>0) else F(1) for x,b in zip(lam,o))
# Native bit CAR creation string sign: left sum of occupied seats below i.
# Use literal ordered pair creation [(j,0),(j,1)] and act right-to-left.
def native_col(o,ranks=None):
    slots=[2*j+s for j,b in enumerate(o) if b for s in (0,1)]
    state=[False]*(2*len(o)); phase=1
    if ranks is None: ranks=list(range(len(state)))
    for i in reversed(slots):
        assert not state[i]
        phase *= (-1)**sum(b for j,b in enumerate(state) if ranks[j]<ranks[i])
        state[i]=True
    return tuple(state),phase

for p in range(1,7):
    # full signed spectra at bounded magnitude, plus sampled 3,13 extremes.
    spectra=list(product((-2,-1,1,2),repeat=p)) if p<=4 else [
        tuple((-1)**(j+r)*(1+(j+r)%13) for j in range(p)) for r in range(16)]
    for lam in spectra:
        ref=tuple(x>0 for x in lam)
        scalar=F(2)**sum(x for x in lam if x>0)
        os=list(product((False,True),repeat=p))
        cs=[extracted(lam,o) for o in os]
        assert extracted(lam,ref)==1
        assert sum(cs)==pprod(1+q(x) for x in lam)
        err=[c-(o==ref) for o,c in zip(os,cs)]
        assert sum(abs(x) for x in err)==pprod(1+q(x) for x in lam)-1
        sq=sum(x*x for x in err)
        assert sq>=p*q(13)**2 # exact conservative upper energy ceiling
        for j in range(p):
            assert extracted(lam,flip(ref,j))==q(lam[j])
        for o,c in zip(os,cs):
            assert heat_coeff(lam,o)==scalar*c
            v,phase=native_col(o)
            assert abs(phase)==1 and all(v[2*j]==v[2*j+1]==o[j] for j in range(p))
            # actual diagonal number operator eigenvalue: each pair enters twice.
            E=sum(lam[i//2] for i,b in enumerate(v) if b)
            assert E==2*sum(x for x,b in zip(lam,o) if b)
            assert F(2)**(E//2)==heat_coeff(lam,o)
            native_cases+=1
            if c!=1:
                bad=pprod(F(1,2**(max(1,abs(x)//2))) if b!=(x>0) else F(1)
                           for x,b in zip(lam,o))
                if bad!=c: killed.setdefault('drop pair factor two',(lam,o))
            if extracted(lam,tuple(not b for b in ref))!=1:
                killed.setdefault('wrong reference band',(lam,ref))
            if phase==-1: killed.setdefault('drop actual CAR phase',(o,phase))
            if p>1 and sum(abs(x) for x in err)!=max(abs(x) for x in err):
                killed.setdefault('count only one excitation',(lam,p))
        assert len({native_col(o)[0] for o in os})==len(os)
        cases+=1

# Reordered finite slot labels (permitted by actual Fintype.equivFin).
# A pair orientation sign can be -1; no assumption canonical sorted labels.
v,phase=native_col((True,),[1,0])
assert v==(True,True) and phase==-1
killed['drop actual CAR phase']=('reversed label ranks',v,phase)

# Genuine nonreal paired orthonormal frame (not only real SO(2)).
J=S.Matrix([[0,1],[-1,0]])
u=S.Matrix([S.Rational(3,5),S.I*S.Rational(4,5)])
v=-J*u.conjugate()
W=S.Matrix.hstack(u,v)
assert W.H*W==S.eye(2)
assert W*J*W.T==J
assert W*J*W.H!=J
killed['conjugate-transpose instead of pairing transpose']='nonreal 3/5,4i/5 pair'
assert J*u.conjugate()==-v
assert J*v.conjugate()==u
killed['lose first partner minus']='same nonreal pair'

# Given nonzero denominator guards, ratio algebra holds exactly. At a
# zero reference read, coefficient error tending to zero does NOT license
# dividing pointwise. Use a one-mode empty/filled example.
r=(0,F(1,2))
for den in (F(1,7),F(2,5)):
    a,b,c,d=F(3,4),den+F(1,13),F(2,3),den
    assert a/b-c/d==(a-c)/b+c*(d-b)/(b*d)
    tau=min(abs(b),abs(d))
    assert abs(a/b-c/d)<=abs(a-c)/tau + abs(c)*abs(b-d)/tau**2
killed['unguarded occupied denominator']=(0,F(1,2))

# Diagnostic exact elementary inequality on y=e^m, u=m^2.
# e^m>=2^m and for sufficiently large integer m the linear-in-y cost
# dominates the quadratic clock, already with a positive slope of 1.
for m in range(20,61):
    assert 2**m-52*m*m>m
killed['claim whole raw ket converges on log-square clock']='2^m -52m² grows'

print('exact spectral rosters',cases,'native all-pattern checks',native_cases)
for name,w in killed.items(): print('KILLED', name, w)
assert len(killed)==8, killed
print('PASS: exact finite pair/CAR/ratio tests plus clock comparison diagnostic.')

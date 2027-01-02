"""Check octet pair traces, regular projection and schedule arithmetic."""
from fractions import Fraction
from itertools import product
import numpy as np
from finite import gamma, chir, spin_j, eye, close

rng = np.random.default_rng(3991)
C = -spin_j @ chir
plus, minus = [C@(eye(4)+s*chir)/2 for s in (1,-1)]
A = [C@g@chir for g in gamma]
for _ in range(16):
    x = rng.normal(size=4)
    S = np.einsum("i,ijk->jk",x,gamma)@np.linalg.inv(C)
    def pair(b,d):
        return -4*np.einsum("ij,kl,ik,jl",b,d,S,S)
    close(pair(plus,minus),8*(x@x))
    close(pair(plus,plus),0)
    aa = np.array([[pair(b,d) for d in A] for b in A])
    close(aa,16*(2*np.outer(x,x)-eye(4)*(x@x)))
    close(-4*pair(plus,minus)/np.trace(aa),1)
    X = rng.normal(size=(16,16))+1j*rng.normal(size=(16,16))
    frame = np.vstack((eye(16),X))
    Q = np.linalg.qr(frame)[0]
    P = Q@Q.conj().T
    M = frame@eye(32)[:16,:]
    close(P@M@(eye(32)-P),M-P)
    assert np.linalg.norm(P[16:,:16]) > .01

# Nested congruences with a nonzero starting residue.
for widths in ((1,3,6,24),(7,7,21,42),(3,15,45,90)):
    for steps in product(range(1,5),repeat=4):
        starts = [137]
        for h,k in zip(steps,widths):
            starts.append(starts[-1]+h*k)
        for l,k in enumerate(widths):
            assert all((n-starts[l])%k==0 for n in starts[l+1:])
            assert 3**(starts[-1]-starts[l]) == np.prod(
                [3**(a*b) for a,b in zip(steps[l:],widths[l:])],dtype=object)
assert Fraction(33,27)<Fraction(5,4)
assert Fraction(5,16)+Fraction(1,100)<Fraction(1,3)
assert Fraction(11,30)+Fraction(1,40)<Fraction(1,2)
assert Fraction(5,400)+Fraction(1,100)<Fraction(1,40)
print("octet Wick coefficients, regular M-P, 768 mesh alignments, continuation margins OK")

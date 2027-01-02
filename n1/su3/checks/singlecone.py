"""Exact parity cancellations and representation tests for the angular argument."""
from math import comb
import numpy as np
from low import avg, ch, C, G, t, close, eye

for k in range(1,46):
    co=[sum((-1)**j*comb(r,j)*2**(k-1-r) for r in range(j,k)) for j in range(k)]
    assert sum(co)==2**(k-1)
    for n in range(1,k,2):
        assert sum(c*(2*j+1)**n for j,c in enumerate(co))==0
for i in range(7):
    for j in range(7-i):
        if (i+j)%2==0:
            assert avg(ch(i,j))==(i+j==0)

s=(C@G[3])[:2,2:]
close(t[3]@s.T,eye(2))
sig=1j*t[:3]@s.T
for i in range(3):
    close(sig[i],sig[i].conj().T)
    for j in range(3):
        close(sig[i]@sig[j]+sig[j]@sig[i],2*(i==j)*eye(2))
for p in ((1.,0.,0.),(0.,1.,0.),(0.,0.,1.),(1.,2.,3.)):
    h=np.linalg.norm(p)
    a=h*eye(2)+np.einsum("j,jab->ab",p,sig)
    d=-h*t[3]-1j*np.einsum("j,jab->ab",p,t[:3])
    close(a,-d@s.T)
    assert np.linalg.matrix_rank(a)==1
print("45 positive heat filters, spins below four, chiral adjoints and null symbol passed")

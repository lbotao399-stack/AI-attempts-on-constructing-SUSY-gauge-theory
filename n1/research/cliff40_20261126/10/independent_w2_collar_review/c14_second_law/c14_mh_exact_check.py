"""Exact 2-mode Gaussian determinant/detailed-balance wiring test, not N6 data."""
from fractions import Fraction as F
# A=0: normalized Stage25 positive factor is det B, with SPD B.
def D(i,j):
    return (2+i)*(2+j)-F(1,4)
def W(i,j):
    return F(1,2)**i * F(1,3)**j
for j in (0,1):
    d0,d1=D(0,j),D(1,j); w0,w1=W(0,j),W(1,j)
    t0,t1=d0*w0,d1*w1
    # Symmetric two-alternative (equal counting) conditional proposal.
    a01=min(1,t1/t0); a10=min(1,t0/t1)
    assert t0*a01==t1*a10
    # Omitting tilt fails for true target.
    assert t0*min(1,w1/w0)!=t1*min(1,w0/w1)
    # Wilson independence proposal on this same finite reference.
    z=w0+w1
    assert t0*w1/z*min(1,d1/d0)==t1*w0/z*min(1,d0/d1)
    print(j,'det',d0,d1,'balance mass',t0*a01,'conditional p1',t1/(t0+t1))

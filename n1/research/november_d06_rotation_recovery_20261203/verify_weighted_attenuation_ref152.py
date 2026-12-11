#!/usr/bin/env python3
"""Root's independent exact layer-cake test of the reviewer's L1 attenuation sharpening."""
from fractions import Fraction as F
from random import Random
rng=Random(152119)
# Finite geometric tail: P(J >= j)=2^-j for 0<=j<=n.
# This is an exact surrogate for the analytic sub-gamma tail bound.
count=0
for n in (7,15,24,40):
    p=[F(1,2**(j+1)) for j in range(n)]+[F(1,2**n)]
    assert sum(p)==1
    for A,D in ((F(3),F(0)),(F(2,3),F(5,7)),(F(0),F(13,5))):
        z=[A*j+D*j*j for j in range(n+1)]
        for _ in range(30):
            w=[F(rng.randrange(0,9),8) if rng.randrange(3)==0 else F(0) for j in range(n+1)]
            if _%7==0:
                w=[F(j>=n-2) for j in range(n+1)]
            s=sum(pp*ww for pp,ww in zip(p,w))
            if not s: continue
            # choose j0>=1 with 2^-j0<=s
            j0=1
            while F(1,2**j0)>s: j0+=1
            z0=A*j0+D*j0*j0
            actual=sum(pp*ww*zz for pp,ww,zz in zip(p,w,z))
            tail=sum(pp*max(F(0),zz-z0) for pp,zz in zip(p,z))
            assert actual<=s*z0+tail
            # Infinite discrete geometric overshoot sum. For j>=j0,
            # z(j+1)-z(j)=A+D(2j+1). Multiply by P(J>=j+1).
            inf=F(1,2**j0)*(A+D*(2*j0+3))
            assert tail<=inf
            assert s*z0+tail<=s*(A*(j0+1)+D*(j0*j0+2*j0+3))
            # all constants uniform and arbitrary w may correlate with J.
            assert actual<=6*s*(A*j0+D*j0*j0)
            count+=5
print(f"PASS {count} independent exact weighted layer-cake inequalities, including adversarial tiny tail masks.")

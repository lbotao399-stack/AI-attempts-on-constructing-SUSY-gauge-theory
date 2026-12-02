"""Exact scalar and joint folded clock comparison fixtures."""
from fractions import Fraction as F
from random import Random
rng=Random(19)
n=0
for t in range(12,33):
    for j in range(1,20):
        z=F(j,20)
        sh=(z**-2-z**2)/2
        kth=(z**-t+z**t)/2
        sth=(z**-t-z**t)/2
        assert sh*(kth-sth)==sh*z**t
        assert sh*z**t < F(3,4*t)
        n+=2
    for i in range(30):
        sig=(1,1,-1,-1)
        zz=[F(rng.randrange(1,20),20) for _ in sig]
        sh=[(z**-2-z*z)/2 for z in zz]
        cs=[(z**-t+z**t)/2 for z in zz]
        sn=[(z**-t-z**t)/2 for z in zz]
        D=[a*b for a,b in zip(sh,sn)]
        u=[F(rng.randrange(1,8),7) for _ in sig]
        b=[F(rng.randrange(-8,9),7) for _ in sig]
        e=[a-bb for a,bb in zip(u,b)]
        def q(w,a,b):return sum(i*j*k for i,j,k in zip(w,a,b))
        G=q(D,u,u); M=q(D,u,b); B=q(D,b,b)
        delta=(q(D,e,e)-B)/G
        r=[a-bb-delta*c for a,bb,c in zip(e,b,u)]
        sgD=[a*s for a,s in zip(D,sig)]
        w=[a*b*s for a,b,s in zip(sh,cs,sig)]
        C=G*q(sgD,u,b)-q(sgD,u,u)*M
        P0=G*(delta*q(w,u,u)-q(w,e,e)+q(w,b,b))/2
        assert C==-G*q(sgD,u,r)/2
        assert P0==-G*q(w,u,r)/2
        assert (P0-C)**2<=(G*F(3,4*t)/2)**2*q([1]*4,u,u)*q([1]*4,r,r)
        gP=sum(D[j]*u[j]**2 for j in (0,1))
        gM=G-gP
        bP=sum(D[j]*u[j]*b[j] for j in (0,1))
        bM=M-bP
        assert B-bP*bP/gP-bM*bM/gM<=B-M*M/G-C*C/G**3
        n+=4
print(f"{n} exact clock, common-weight and projection assertions passed")

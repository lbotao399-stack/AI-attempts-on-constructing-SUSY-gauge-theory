from fractions import Fraction as Q
from itertools import product
from random import Random
import hashlib, sys
from pathlib import Path

p=Path(sys.argv[1])
for name,sha in {
    "actual_point_to_set_entropy.md":"1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4",
    "collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
    "actual_scalar_source_entropy.md":"ef917c7b875f30f4472b435d31505faea48424c1",
    "next149.md":"00387ed2dbe5fd2a07759c3ef2d610feb522d0b6"}.items():
    b=(p/name).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==sha

# Finite positive probability exact rational independent factorization and tilt.
# X' of size 3, separator Z size 2, exterior Y size 4, normalized Haar counting.
rng=Random(150331)
counts=0
for _ in range(220):
    I,J,K=range(3),range(2),range(4)
    ri={(i,z):Q(rng.randint(1,9)) for i,z in product(I,J)}
    rk={(z,y):Q(rng.randint(1,17)) for z,y in product(J,K)}
    tilt={(i,z,y):Q(rng.randint(1,12),3) for i,z,y in product(I,J,K)}
    lo,hi=min(tilt.values()),max(tilt.values())
    cap=hi/lo  # exact normalization cap exp(2d), sharper than symmetric envelope
    P={k:ri[k[:2]]*rk[k[1:]]*tilt[k] for k in tilt}
    mass=sum(P.values())
    P={k:v/mass for k,v in P.items()}
    P_z={z:sum(P[i,z,y] for i,y in product(I,K)) for z in J}
    P_y={y:sum(P[i,z,y] for i,z in product(I,J)) for y in K}
    P_zy={(z,y):sum(P[i,z,y] for i in I) for z,y in product(J,K)}
    P_iz={(i,z):sum(P[i,z,y] for y in K) for i,z in product(I,J)}
    R={}
    L=max(len(J)*P_zy[z,y]/P_y[y] for z,y in product(J,K))
    for y in K:
        R[y]=0
        for i,z in product(I,J):
            ref=ri[i,z]/sum(ri[a,z] for a in I)
            czY=P[i,z,y]/P_zy[z,y]
            cz=P_iz[i,z]/P_z[z]
            assert 1/cap<=czY/ref<=cap and 1/cap<=cz/ref<=cap
            assert 1/(cap**2)<=czY/cz<=cap**2
            m=P[i,z,y]/(P_iz[i,z]*P_y[y])
            assert m<=cap**2*L/(len(J)*P_z[z])
            R[y]+=m*m*P_iz[i,z]
        assert R[y]>=1
    assert sum(P_y[y]*R[y] for y in K)==sum(P[i,z,y]**2/(P_iz[i,z]*P_y[y]) for i,z,y in product(I,J,K))
    assert sum(P[i,z,y]/(len(J)*P_z[z]) for i,z,y in product(I,J,K))==1
    assert sum(P_y[y]*R[y] for y in K)<=cap**2*L
    counts+=1

# Attenuated edge quadratic identity: random rational O(2) transports,
# arbitrary two-site vector; sign may include anti-periodic crossing seam.
sq=lambda x:sum(v*v for v in x)
hops=0
for t in (Q(0),Q(1,3),Q(1,2),Q(4,5),Q(1)):
    for n in range(-5,6):
        n=Q(n); c=(1-n*n)/(1+n*n); s=2*n/(1+n*n)
        for eta in [-1,1]:
            for _ in range(7):
                x=tuple(Q(rng.randrange(-7,8)) for i in range(2))
                y=tuple(Q(rng.randrange(-7,8)) for i in range(2))
                Ty=(eta*(c*y[0]-s*y[1]),eta*(s*y[0]+c*y[1]))
                direct=(sq(x)+sq(y))/2-t*sum(a*b for a,b in zip(x,Ty))
                expanded=(t*sq(tuple(a-b for a,b in zip(x,Ty)))+(1-t)*(sq(x)+sq(y)))/2
                assert direct==expanded>=0
                hops+=1
print("PASS:",counts,"conditional likelihood ratio and full finite Rényi-2 identities;",hops,"exact attenuated seam edge identities; five source pins")

# Independent weighted HS AM-GM and mixed polarization arithmetic.
hs_count=pol_count=0
for _ in range(200):
    lam=[Q(rng.randint(1,13),rng.randint(1,9)) for i in range(5)]
    J=[[Q(0) for i in range(5)] for j in range(5)]
    for i in range(5):
        for j in range(i,5):
            J[i][j]=J[j][i]=Q(rng.randint(-8,8),rng.randint(1,7))
    lhs=sum(J[i][j]**2/(lam[i]*lam[j]) for i,j in product(range(5),repeat=2))
    rhs=sum(J[i][j]**2/lam[i]**2 for i,j in product(range(5),repeat=2))
    assert lhs<=rhs
    hs_count+=1
    # balanced h norm h=7l/5, n=49/25; use integer perfect square to avoid radicals.
    r=Q(rng.randint(1,17),rng.randint(1,7))
    n=rng.randint(1,11)**2
    norm=r*int(n**.5)
    assert norm**2==r*r*n
    a,b,c=(Q(rng.randint(-7,7),rng.randint(1,5)) for k in range(3))
    p=a+2*r*b+r*r*c
    m=a-2*r*b+r*r*c
    assert (p-m)/(4*r)==b
    assert norm**2+r*r*n==2*norm**2
    pol_count+=1
print("PASS:",hs_count,"weighted symmetric Hilbert–Schmidt AM-GM tests;",pol_count,"balanced mixed polarization identities")

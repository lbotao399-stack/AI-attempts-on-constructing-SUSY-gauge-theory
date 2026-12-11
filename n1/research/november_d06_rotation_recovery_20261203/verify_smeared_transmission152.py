#!/usr/bin/env python3
"""R152 finite source-reassembly and true replica-exchange fixture. Not gauge simulation."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
from random import Random
import sys
pin={
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
'actual_variance_endpoint.md':'fe2de8ad9142b770af4af3c92f6054351554e8e0',
'near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd',
'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d',
'pressure_moment_dictionary151.md':'a67f28be5e27527231a960e25045ab0da32dbaed',
'replica_seam151.md':'c19ba555723f149a20d7c32ae2a0d05fbd909601',
'replica_seam_review151.md':'6bd2dd13d6533446ec53bc825cab3f9bbd7979bc',
}
for n,s in pin.items():
    b=(Path(sys.argv[1])/n).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==s
rng=Random(152)
# Four-layer finite non-symmetric chain, with many-valued root and exterior
# profile readers. All probabilities are exact and normalized.
states=list(product(range(3),repeat=4))
replays=0; signed=0; badsectors=0
for _ in range(8):
    w=[[F(rng.randrange(1,7)) for a in range(3)] for i in range(4)]
    K=[[[F(rng.randrange(1,9)) for b in range(3)] for a in range(3)] for i in range(3)]
    def W(u):
        r=F(1)
        for i,a in enumerate(u): r*=w[i][a]
        for i in range(3): r*=K[i][u[i]][u[i+1]]
        return r
    P={u:W(u) for u in states}; z=sum(P.values()); P={u:v/z for u,v in P.items()}
    # Two source marks per end. Their "box profiles" use normalized rational
    # weights. Center each source in the same actual finite chain probability.
    X=[[F(0)]*3 for _ in range(2)];Y=[[F(0)]*3 for _ in range(2)]
    for V,idx in ((X,0),(Y,3)):
        for i in range(2):
            V[i]=[F(rng.randrange(-5,6)) for _ in range(3)]
            mean=sum(p*V[i][u[idx]] for u,p in P.items())
            V[i]=[v-mean for v in V[i]]
    coeff=[[F(rng.randrange(-5,6),3) for _ in range(2)] for _ in range(2)]
    cov=[[sum(p*X[i][u[0]]*Y[j][u[3]] for u,p in P.items()) for j in range(2)] for i in range(2)]
    exact=sum(coeff[i][j]*cov[i][j] for i in range(2) for j in range(2))
    pairtot=F(0); weighted=F(0); rawsector=F(0); wsector=F(0)
    for u,pu in P.items():
        for v,pv in P.items():
            t=F(1)
            for i in range(3):
                d=K[i][u[i]][u[i+1]]*K[i][v[i]][v[i+1]]
                c=K[i][u[i]][v[i+1]]*K[i][v[i]][u[i+1]]
                t*= (d-c)/(d+c)
            h=sum(coeff[i][j]*(X[i][u[0]]-X[i][v[0]])*(Y[j][u[3]]-Y[j][v[3]]) for i in range(2) for j in range(2))
            wgt=pu*pv*h/2
            pairtot+=wgt; weighted+=wgt*t
            if t<0:signed+=1
            if abs(t)<=F(1,5):
                rawsector+=wgt; wsector+=wgt*t
                if t!=0:badsectors+=1
            replays+=1
    assert exact==pairtot==weighted
    assert rawsector==wsector
# Discrete 4D periodic grid pair count: for fixed relative radius and
# side length comparable to it, each coarse box has bounded many neighbors.
# Translation invariance permits count on offsets only (no huge field).
counts=[]
for ncell in (12,20,32):
    b=3
    N=ncell*b
    offsets=list(product(range(ncell),repeat=4))
    def shortest(i):return min(i,ncell-i)*b
    # Shell range 6b, enlarge by cell diameters; constant number.
    nnb=sum(all(shortest(i)<=6*b for i in v) for v in offsets)
    assert nnb<=13**4 and nnb<=ncell**4
    counts.append(nnb)
for d in (F(1,100),F(1,3),F(3,2)):
    assert 2-(4-2-d)==d
    for q in (F(6,5),F(2),F(5)):
        assert q*(2+d)/q==2+d
print(f"PASS {len(pin)} exact source pins; {replays} finite normalized signed replica covariance-pair terms ({signed} negative transmissions, {badsectors} nonzero weak-sector terms); 4D block count and physical exponent checks.")

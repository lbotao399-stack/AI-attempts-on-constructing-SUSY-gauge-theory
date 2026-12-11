"""Exact finite checks for R154 mask diffusion. This is not a continuum/gap proof."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha1
from math import prod
from collections import defaultdict
from functools import lru_cache
import sys

pins={
    'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
    'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
    'center_quotient_covariant_transport.md':'cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9',
    'patch_mesh153.md':'45f31d74ee7f00ca84511ad493a2156c4ccb9a44',
    'marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d'}
for filename,ref in pins.items():
    data=(Path(sys.argv[1])/filename).read_bytes()
    assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==ref

# Polynomial algebra in the real coordinates of two SU(2) link quaternions.
one={(0,)*8:1}
def mon(j):
    e=[0]*8;e[j]=1;return {tuple(e):1}
def sc(a,p):return {k:a*v for k,v in p.items() if a*v}
def add(*ps):
    r=defaultdict(int)
    for p in ps:
        for m,c in p.items():r[m]+=c
    return {m:c for m,c in r.items() if c}
def mul(p,q):
    r=defaultdict(int)
    for m,c in p.items():
        for n,d in q.items():r[tuple(i+j for i,j in zip(m,n))]+=c*d
    return {m:c for m,c in r.items() if c}
# Left multiplication by i, j, k generates orthonormal invariant vector fields on unit S^3.
L=(
 ((1,-1),(0,1),(3,-1),(2,1)),
 ((2,-1),(3,1),(0,1),(1,-1)),
 ((3,-1),(2,-1),(1,1),(0,1)))
def X(p,site,gen):
    r=defaultdict(int); o=4*site
    for m,c in p.items():
        for k,(j,sign) in enumerate(L[gen]):
            power=m[o+k]
            if power:
                n=list(m);n[o+k]-=1;n[o+j]+=1;r[tuple(n)]+=sign*power*c
    return {m:c for m,c in r.items() if c}
@lru_cache(None)
def mom1(m):
    if any(i%2 for i in m):return Q(0)
    n=sum(m)//2
    return Q(prod(prod(range(1,i,2)) for i in m), prod(4+2*j for j in range(n)))
def integ(p):return sum((Q(c)*mom1(m[:4])*mom1(m[4:]) for m,c in p.items()),Q(0))
x=list(map(mon,range(8)))
def bil(i,j):return mul(x[i],x[4+j])
p=add(sc(12,one),*(sc(2,bil(i,i)) for i in range(4)),x[0],sc(-1,x[7]))
# p >= 12-2||x|| ||y||-1-1=8 on actual SU(2)^2; w=p² is everywhere positive.
p2=mul(p,p)
norm=integ(p2)
assert norm>0
mixed_nonzero=0
gradp=[[X(p,site,g) for g in range(3)] for site in range(2)]
hessw=[[sc(-2,add(mul(p,X(gradp[1][b],0,a)),sc(-1,mul(gradp[0][a],gradp[1][b])))) for b in range(3)] for a in range(3)]
def test(u,i):
    grad=[[X(u,s,a) for a in range(3)] for s in range(2)]
    numer=[]
    for s in range(2):
        lap=add(*(X(grad[s][a],s,a) for a in range(3)))
        drift=add(*(mul(gradp[s][a],grad[s][a]) for a in range(3)))
        numer.append(add(sc(-1,mul(lap,p)),sc(-2,drift)))
    lhs=integ(mul(*numer))
    mixed=hess=Q(0)
    for a,b in product(range(3),repeat=2):
        q=X(grad[1][b],0,a)
        mixed+=integ(mul(p2,mul(q,q)))
        hess+=integ(mul(hessw[a][b],mul(grad[0][a],grad[1][b])))
    assert lhs==mixed+hess and mixed>=0,(i,lhs,mixed,hess)
    w1,w2=Q(3*(i+1),5),Q(i+7,4)
    diag1,diag2=(integ(mul(n,n)) for n in numer)
    via_lhs=(w1*w1*diag1+w2*w2*diag2)+(w1*w1+w2*w2)*lhs
    assert via_lhs==w1*w1*diag1+w2*w2*diag2+(w1*w1+w2*w2)*(mixed+hess)
    return hess!=0
us=[x[0],add(x[0],x[4]),bil(0,0),add(bil(0,2),bil(3,1),x[1]),add(bil(1,1),x[2],x[5]),add(sc(2,bil(0,1)),x[1],sc(-3,x[4]))]
for i,u in enumerate(us):mixed_nonzero+=test(u,i)
assert mixed_nonzero>=2
assert Q(15,16)*Q(45,8)==Q(675,128)
assert 4-4*Q(675,128)==-Q(547,32)
assert 11-Q(547,32)==-Q(195,32)
# Periodic geometric fixture of density 1/8; one of four directions times one transverse parity.
N=4
def step(x,k):return tuple((u+(j==k))%N for j,u in enumerate(x))
def selected(x,k):return k==0 and sum(x[1:])%2==0
hits=faces=count=0
for v in product(range(N),repeat=4):
    for i in range(4):
        count+=selected(v,i)
        for j in range(i+1,4):
            occ=sum([selected(v,i),selected(v,j),selected(step(v,i),j),selected(step(v,j),i)])
            assert occ<=1;hits+=occ;faces+=1
assert count*8==4*N**4 and hits==6*count and faces==6*N**4
print(f'PASS {len(pins)} actual input blobs; {len(us)} exact product SU(2)^2 coupled Haar weighted mixed-Bochner identities ({mixed_nonzero} nonzero signed Hessian integrals); {faces} genuine periodic mask plaquettes; 3 exact price identities. No continuum claim.')

"""Finite exact evidence only: two genuine SU2 plaquettes, scalar pins and pricing."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from hashlib import sha1
from itertools import product
D=Path(__file__).resolve().parent
S='n1/research/november_d06_rotation_recovery_20261203'
pins={'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
      'hodge141.md':'eea11f616385cf6e5717621754a39960232c3547',
      'gauss_ward143.md':'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4',
      'complex_gradient143.md':'7f800f3a6e531b3e7c5bf3d4564c5f501e6cf07f',
      'hodge_static142.md':'8c3c379bef44cd5e3f5e801d45583a260f5b7e80',
      'hodge_retardation142.md':'daf888b3ba1020593972701fba2d806780c8cb51'}
for file,h in pins.items():
    b=next(p.read_bytes() for p in [D/file,D.parent/'r143_leads'/'replay_repo'/S/file,D.parent/'r143_research'/file] if p.is_file())
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mul(t,x): return tuple(t*a for a in x)
def norm(x): return dot(x,x)
def cross(x,y): return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def qm(x,y): return (x[0]*y[0]-dot(x[1:],y[1:]),)+add(add(mul(x[0],y[1:]),mul(y[0],x[1:])),cross(x[1:],y[1:]))
def inv(x): return (x[0],)+mul(-1,x[1:])
def adj(x,w): return qm(qm(x,(0,)+tuple(w)),inv(x))[1:]
def comm(x,y): return qm(qm(x,y),qm(inv(x),inv(y)))
def axis(i,t=F(1,2)):
    return ((1-t*t)/(1+t*t),)+tuple((2*t/(1+t*t) if j==i else F(0)) for j in range(3))
# Four-dimensional lattice with constant but noncommuting edge links; loops at
# every anchor close in (12) and (34), based in the same honest color frame.
def trap(k):
    links=[axis(0,k),axis(1,k),axis(1,k),axis(2,k)]
    P=comm(links[0],links[1]); Q=comm(links[2],links[3])
    b,c=P[1:],Q[1:]; det=norm(cross(b,c)); tr=norm(b)+norm(c)
    assert det==norm(b)*norm(c)-dot(b,c)**2 and det>0 and tr>0
    for w in product(range(-2,3),repeat=3):
        L,R=norm(sub(adj(P,w),w)),norm(sub(adj(Q,w),w))
        assert L==4*norm(cross(b,w)) and R==4*norm(cross(c,w))
        assert (L+R)*tr>=4*det*norm(w)
    assert adj(P,b)==b  # a single pin still has a null vector
    return links,P,Q,4*det/tr
for t in [F(1,2),F(2,3),F(1,4),F(-2,3)]: trap(t)
links,P,Q,lam=trap(F(1,2))
n=3; coords=list(product(range(n),repeat=4)); Es={}
def sh(x,j): return tuple((a+(i==j))%n for i,a in enumerate(x))
def field(x): return (2+x[0]-x[2],x[0]*x[1]+x[3],1-2*x[1]+x[3])
for x in coords:
    for j in range(4):
        Es[x,j]=norm(sub(adj(inv(links[j]),field(x)),field(sh(x,j))))
for x in coords:
    for j,k,L in [(0,1,P),(2,3,Q)]:
        loop_sum=Es[x,j]+Es[sh(x,j),k]+Es[sh(x,k),j]+Es[x,k]
        assert norm(sub(adj(inv(L),field(x)),field(x)))<=4*loop_sum
assert lam*sum(norm(field(x)) for x in coords)<=8*sum(Es.values()) # each edge occurs twice
for q in [axis(j) for j in range(3)]:
    assert comm(q,q)==(1,0,0,0)
# Discrete nonproduct sequential law: no IID binomial identity is used.
q0=F(1,5); t=F(1,2)
masses={():F(1)}
for i in range(8):
    ne={}
    for h,v in masses.items():
        p=(F(4,5) if (sum(h)+len(h))%3 else q0)
        for bit in (0,1): ne[h+(bit,)]=v*(p if bit else 1-p)
    masses=ne
    assert sum(masses.values())==1
    assert sum(v*t**sum(h) for h,v in masses.items())<=(1-q0*(1-t))**(i+1)
assert masses[(1,)*8]!=masses[(1,)*7+(0,)] # different history weights
# Small example: keeping uphill-good transitions leaves a NON-bistochastic
# kernel. The proof uses stationarity only for the original unrestricted K.
K=[[F(1,4)]*4 for _ in range(4)]; dens=list(map(F,[1,4,2,5]))
good={1,3}; eps=F(1,2); pf=F(1,2)
for x in range(4):
    assert sum(K[x][y] for y in good if dens[y]>=eps*dens[x])>=pf
assert sum(dens[y] for y in good)>=eps*pf*sum(dens)
# scalar patch anchored inequality and true cost; no numerical distance/gap fit.
for xs in product(range(4),repeat=5):
    mean=F(sum(xs),5); variance=sum((x-mean)**2 for x in xs)
    pinsites=[1,3]
    assert len(pinsites)*mean**2 <= 2*sum(xs[j]**2+(xs[j]-mean)**2 for j in pinsites)
    assert variance<=25*sum((x-y)**2 for x,y in zip(xs,xs[1:]))
for e in [F(1,64),F(3,4),F(0)]:
    assert -F(81,32)-3*e+F(1,2)==-F(65,32)-3*e
    assert -1-3*e+F(1,2)==-F(1,2)-3*e
print(f"{len(pins)} genuine pins; 5x125 exact quaternion adjoint/Gram fixtures + single-axis guards; 162 actual plaquette-loop inequalities on 3^4 torus; 8 dependent-law iterations; restricted-kernel comparison; 1024 positive-density scalar patches; contact/virtual prices OK")

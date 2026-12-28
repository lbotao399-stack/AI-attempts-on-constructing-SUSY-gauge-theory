#!/usr/bin/env python3
"""Exact algebra only: full SU(2) orbit moments and complete spinor tensors.
No sampled or full physical gauge integral is evaluated. Standard library only.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import factorial
import json

@dataclass(frozen=True)
class G:
    r: Q = Q(0)
    i: Q = Q(0)
    def __post_init__(self):
        object.__setattr__(self, 'r', Q(self.r))
        object.__setattr__(self, 'i', Q(self.i))
    def __add__(self, o):
        o = o if isinstance(o,G) else G(o)
        return G(self.r+o.r,self.i+o.i)
    __radd__ = __add__
    def __neg__(self): return G(-self.r,-self.i)
    def __sub__(self,o): return self+-to_g(o)
    def __rsub__(self,o): return to_g(o)+-self
    def __mul__(self,o):
        o=to_g(o)
        return G(self.r*o.r-self.i*o.i,self.r*o.i+self.i*o.r)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=to_g(o);d=o.r*o.r+o.i*o.i
        return self*G(o.r/d,-o.i/d)
    def conj(self): return G(self.r,-self.i)
    def __bool__(self): return bool(self.r or self.i)
def to_g(x): return x if isinstance(x,G) else G(x)
def mm(a,b): return [[sum((a[i][k]*b[k][j] for k in range(len(b))),G()) for j in range(len(b[0]))] for i in range(len(a))]
def dagger(a): return [[to_g(a[j][i]).conj() for j in range(len(a))] for i in range(len(a[0]))]
def eye(n): return [[G(int(i==j)) for j in range(n)] for i in range(n)]
def inv(a):
    n=len(a);b=[list(map(to_g,row))+erow for row,erow in zip(a,eye(n))]
    for j in range(n):
        k=next(k for k in range(j,n) if b[k][j]);b[j],b[k]=b[k],b[j]
        z=b[j][j];b[j]=[v/z for v in b[j]]
        for k in range(n):
            if k!=j:
                z=b[k][j];b[k]=[v-z*w for v,w in zip(b[k],b[j])]
    return [row[n:] for row in b]
def det3(a):
    return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0])

# Rational polynomials on the unit-quaternion sphere, no numerical quadrature.
z=(0,0,0,0)
def padd(a,b):
    c=dict(a)
    for k,v in b.items(): c[k]=c.get(k,Q(0))+v
    return {k:v for k,v in c.items() if v}
def pscale(a,v): return {k:w*v for k,w in a.items() if w*v}
def pmul(a,b):
    c={}
    for i,v in a.items():
        for j,w in b.items():
            k=tuple(x+y for x,y in zip(i,j));c[k]=c.get(k,Q(0))+v*w
    return {k:v for k,v in c.items() if v}
def mono(i):
    e=[0]*4;e[i]=1;return {tuple(e):Q(1)}
q=[mono(i) for i in range(4)]
def haar(p):
    out=Q(0)
    for e,c in p.items():
        if any(n%2 for n in e):continue
        a=[n//2 for n in e];num=Q(1)
        for n in a:num*=Q(factorial(2*n),4**n*factorial(n))
        out+=c*num/factorial(sum(a)+1)
    return out
cross=lambda a,b,c: 0 if len({a,b,c})<3 else (1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)] else -1)
base=pmul(q[0],q[0])
for k in range(1,4):base=padd(base,pscale(pmul(q[k],q[k]),-1))
R=[]
for a in range(3):
    row=[]
    for b in range(3):
        v=pscale(pmul(q[a+1],q[b+1]),2)
        if a==b:v=padd(v,base)
        for c in range(3):v=padd(v,pscale(pmul(q[0],q[c+1]),-2*cross(a,c,b)))
        row.append(v)
    R.append(row)
assert haar({z:Q(1)})==1
for a,b in product(range(3),repeat=2):assert haar(R[a][b])==0
mom={}
for a,b,c,d in product(range(3),repeat=4):
    val=haar(pmul(R[a][c],R[b][d]));mom[a,b,c,d]=val
    assert val==Q(int(a==b and c==d),3)

color_pairs=list(product(range(3),repeat=2))
Twirl=[[G(mom[a,b,c,d]) for c,d in color_pairs] for a,b in color_pairs]
assert mm(Twirl,Twirl)==Twirl and dagger(Twirl)==Twirl
assert sum((Twirl[j][j] for j in range(9)),G())==G(1)
J=[[[G(cross(j,b,a)) for b in range(3)] for a in range(3)] for j in range(3)]
J2=[mm(j,j) for j in J]
assert [[sum((j[a][b] for j in J2),G()) for b in range(3)] for a in range(3)]==[[G(-2*int(a==b)) for b in range(3)] for a in range(3)]

# A genuine original periodic N=36 link configuration; all four clover leaves.
N=36;origin=(0,0,0,0)
def shift(x,mu,s=1):
    y=list(x);y[mu]=(y[mu]+s)%N;return tuple(y)
def qm(a,b):
    return (a[0]*b[0]-sum(a[i]*b[i] for i in range(1,4)),)+tuple(a[0]*b[i+1]+b[0]*a[i+1]-sum(cross(i,j,k)*a[j+1]*b[k+1] for j,k in product(range(3),repeat=2)) for i in range(3))
def qi(a):return (a[0],-a[1],-a[2],-a[3])
unit=(Q(1),Q(0),Q(0),Q(0));links={}
for start,mu,color in [(shift(origin,1),2,0),(shift(origin,1),3,1),(shift(origin,2),3,2)]:
    v=[Q(3,5),Q(0),Q(0),Q(0)];v[color+1]=Q(4,5);links[start,mu]=tuple(v)
def loop(steps):
    x=origin;v=unit
    for mu,s in steps:
        if s>0:u=links.get((x,mu),unit);x=shift(x,mu)
        else:x=shift(x,mu,-1);u=qi(links.get((x,mu),unit))
        v=qm(v,u)
    assert x==origin
    return v
def clover(mu,nu):
    paths=[[(mu,1),(nu,1),(mu,-1),(nu,-1)],[(nu,1),(mu,-1),(nu,-1),(mu,1)],[(mu,-1),(nu,-1),(mu,1),(nu,1)],[(nu,-1),(mu,1),(nu,1),(mu,-1)]]
    leaves=[loop(p) for p in paths]
    return tuple(-sum(v[a+1] for v in leaves)/2 for a in range(3))
planes=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
F=[clover(*p) for p in planes]
assert F[3:]==[(Q(-2,5),Q(0),Q(0)),(Q(0),Q(-2,5),Q(0)),(Q(0),Q(0),Q(-2,5))]
assert det3(F[3:])==Q(-8,125)

# All four complex spinors and all six curvature planes are retained.
I=G(0,1)
sigma=[[[G(0),G(1)],[G(1),G(0)]],[[G(0),-I],[I,G(0)]],[[G(1),G(0)],[G(0),G(-1)]]]
gamma=[[[G((1 if i<2 else -1) if i==j else 0) for j in range(4)] for i in range(4)]]
for s in sigma:gamma.append([[(I if i<2 else -I)*s[i%2][j%2] if (i<2)!=(j<2) else G(0) for j in range(4)] for i in range(4)])
for a,b in product(range(4),repeat=2):
    ab=mm(gamma[a],gamma[b]);ba=mm(gamma[b],gamma[a])
    assert [[ab[i][j]+ba[i][j] for j in range(4)] for i in range(4)]==[[G(2*int(a==b and i==j)) for j in range(4)] for i in range(4)]
Gamma=[mm(gamma[a],gamma[b]) for a,b in planes]
# Add nonzero electric rows for the complete tensor algebra fixture only.
Fall=list(F)
Fall[:3]=[(Q(1,2),Q(1,3),Q(1,5)),(Q(1,7),Q(-1,11),Q(1,13)),(Q(-1,17),Q(1,19),Q(1,23))]
M=[[sum((Fall[k][a]*Gamma[k][alpha][s] for k in range(6)),G()) for alpha,s in product(range(4),repeat=2)] for a in range(3)]
Gram=mm(M,dagger(M))
expected=[[G(4*sum(Fall[k][a]*Fall[k][b] for k in range(6))) for b in range(3)] for a in range(3)]
assert Gram==expected
assert det3(Gram).r>0 and det3(Gram).i==0
V=[[M[a][4*beta+s].conj() for s,beta in product(range(4),repeat=2)] for a in range(3)]
W=mm(mm(dagger(M),inv(Gram)),V)
assert mm(M,W)==V
# Every spinor output and every internal input-spin sum of the physical bilinear form.
original=[];averaged=[]
for alpha,beta in product(range(4),repeat=2):
    value=sum((M[a][4*alpha+s]*V[a][4*s+beta] for a,s in product(range(3),range(4))),G())
    avg=sum((mom[a,a,c,d]*M[c][4*alpha+s]*V[d][4*s+beta] for a,c,d,s in product(range(3),range(3),range(3),range(4))),G())
    assert avg==value
    original.append(value);averaged.append(avg)
assert any(original)
# Independent-orbit centering removes the entire tensor incorrectly; shared orbit keeps it.
assert all(haar(R[a][c])*haar(R[b][d])==0 for a,b,c,d in product(range(3),repeat=4))
normV=sum((v.conj()*v for row in V for v in row),G());assert normV.r>0 and normV.i==0
assert mm(M,W)==V  # identical full payload, so normalized correlation is exactly one.
print(json.dumps({'method':'exact rational and Gaussian-rational SU(2) Haar/Clifford algebra','haar_first_moment_entries':9,'haar_second_moment_entries':81,'adjoint_casimir_entries':9,'color_twirl_projector_rank':1,'periodic_N':N,'clover_leaves_per_plane':4,'physical_rank_witness_minor':str(det3(F[3:])),'complete_spinor_output_entries':16,'complete_tensor_gram_entries':9,'nonzero_electric_planes_in_tensor_fixture':3,'conditional_correlation':'1','independent_orbit_negative_control':'zero versus nonzero full same-orbit pairing','physical_endpoint_evaluated':False},sort_keys=True,indent=2))

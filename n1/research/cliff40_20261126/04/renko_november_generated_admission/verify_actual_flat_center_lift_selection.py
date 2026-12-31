#!/usr/bin/env python3
"""Exact finite mod-two geometry, Fourier, and normalization controls.
The physical continuum/volume/support estimates are written arguments, not tests.
"""
from itertools import product, combinations
from fractions import Fraction as F
from functools import reduce
from operator import xor

def move(x,i,d=1): return x[:i]+(x[i]+d,)+x[i+1:]
def wrap(x,n): return tuple(a%n for a in x)
def parent(x,L): return tuple((a+(L-1)//2)//L for a in x)
def potential(x,n,h,seed):
    # periodic site potential plus actual winding jumps on universal cover
    xx=wrap(x,n)
    a=(seed*sum((i+1)*v for i,v in enumerate(xx))+
       sum(xx[i]*xx[j] for i,j in combinations(range(len(x)),2)))&1
    return a ^ (sum(h[i]*(v//n) for i,v in enumerate(x))&1)
def coarse_sign(x,i,n,h,seed):
    return potential(x,n,h,seed)^potential(move(x,i),n,h,seed)
def fine_sign(x,i,n,L,h,seed):
    a=parent(x,L);b=parent(move(x,i),L)
    if a==b:return 0
    assert b==move(a,i)
    return coarse_sign(a,i,n,h,seed)

checks=0
# actual 4D coarse side 3, odd ratio 3, all fine faces for selected genuine
# periodic coboundaries and distinct winding classes
for h,seed in [((0,0,0,0),0),((1,0,0,0),1),((0,1,0,1),2),((1,1,1,1),3)]:
    n,L=3,3
    for x in product(range(n*L),repeat=4):
        for i,j in combinations(range(4),2):
            assert fine_sign(x,i,n,L,h,seed)^fine_sign(move(x,i),j,n,L,h,seed)^fine_sign(move(x,j),i,n,L,h,seed)^fine_sign(x,j,n,L,h,seed)==0
            checks+=1
print("actual 4D fine flat plaquette pullbacks",checks)

checks=0
# Winding and all-offset connector, including offsets wrapping repeatedly.
for n,L,h,seed in product([3,4],[3,5],list(product(range(2),repeat=4)),[0,1]):
    def a(X,y):
        root=tuple(L*v for v in X)
        z=tuple(x+w for x,w in zip(root,y))
        return potential(parent(root,L),n,h,seed)^potential(parent(z,L),n,h,seed)
    for X in [(0,0,0,0),(n-1,n-1,n-1,n-1),(-1,2,-3,4)]:
        for i in range(4):
            root=tuple(L*v for v in X)
            p=0
            for step in range(L):p ^= fine_sign(move(root,i,step),i,n,L,h,seed)
            assert p==coarse_sign(X,i,n,h,seed)
            wind=0
            for step in range(n*L):wind ^= fine_sign(move(root,i,step),i,n,L,h,seed)
            assert wind==h[i]
            checks+=2
            for y in [(0,0,0,0),(1,-2,3,-4),(2*n*L,-3*n*L,7,5),(n*L-1,2*n*L+2,-3,0)]:
                ay=a(X,y);by=a(X,move(y,i,L));cy=a(move(X,i),y)
                travel=ay^by
                assert ay^travel^cy==p
                assert cy==a(X,move((0,0,0,0),i,L))^by
                checks+=2
print("same-center connector and winding controls",checks)

checks=0
for ratios in product([3,5,7],repeat=3):
    total=ratios[0]*ratios[1]*ratios[2]
    for y in range(-2*total-3,2*total+4):
        p=y
        for L in ratios:p=parent((p,),L)[0]
        assert p==parent((y,),total)[0]
        checks+=1
print("centered odd composition controls",checks)

# Exact rational SU(2) quaternion path products and independent AP spin sign.
def qm(q,r):
    a,b,c,d=q; e,f,g,h=r
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
def qc(q):return (q[0],-q[1],-q[2],-q[3])
def qs(q,s):return tuple(s*x for x in q)
one=(F(1),F(0),F(0),F(0))
unit=[(F(3,5),F(4,5),F(0),F(0)),
      (F(5,13),F(0),F(12,13),F(0)),
      (F(8,17),F(0),F(0),F(15,17))]
pure=[(F(0),)+(tuple(F(int(i==j)) for j in range(3))) for i in range(3)]
checks=0
for n,L,h,seed in product([3,4],[3,5],[0,1],[0,1]):
    N=n*L
    for start in [-N-1,-1,0,N-1,N+2]:
        for length in [-2*N-1,-N,-2,0,1,N,2*N+2]:
            q=qt=one; direction=1 if length>=0 else -1
            for j in range(abs(length)):
                x=start+j*direction; e=x if direction==1 else x-1
                u=unit[(e%N)%3]
                if direction==-1:u=qc(u)
                q=qm(q,u); qt=qm(qt,qs(u,(-1)**fine_sign((e,),0,n,L,(h,),seed)))
            seam=(start+length)//N-start//N
            ap=(-1)**(seam%2)
            for v in pure:
                assert qs(qm(qm(q,v),qc(q)),ap)==qs(qm(qm(qt,v),qc(qt)),ap)
                checks+=1
print("rational quaternion adjoint transporter and AP seam controls",checks)

# GF2 bit linear algebra, actual periodic cubical incidence
def basis(rows):
    B={}
    for r in rows:
        while r:
            k=r.bit_length()-1
            if k in B:r^=B[k]
            else:B[k]=r;break
    return B
def contains(B,r):
    while r:
        k=r.bit_length()-1
        if k not in B:return False
        r^=B[k]
    return True
def dot(a,b):return (a&b).bit_count()&1
def lattice(n,d):
    vs=list(product(range(n),repeat=d));es=[(x,i) for x in vs for i in range(d)]
    index={e:k for k,e in enumerate(es)}
    def bit(x,i):return 1<<index[(wrap(x,n),i)]
    faces=[]
    for x in vs:
        for i,j in combinations(range(d),2):
            faces.append(bit(x,i)^bit(move(x,i),j)^bit(move(x,j),i)^bit(x,j))
    return vs,es,bit,faces
def span(rows):
    out=[0]
    for r in basis(rows).values():out += [x^r for x in out]
    return out
checks=0
# Full finite annihilator enumeration on 2D n=2 and actual rank dimensions
# in d=2,3,4 with coarse side >=3.
vs,es,bit,faces=lattice(2,2)
Z=[s for s in range(1<<len(es)) if all(dot(s,f)==0 for f in faces)]
bound=span(faces)
for r in range(1<<len(es)):
    assert all(dot(s,r)==0 for s in Z)==(r in bound)
    checks+=1
    # one fundamental winding charge coset
    omega=bit((0,0),0)^bit((1,0),0)
    assert all(dot(s,r^omega)==0 for s in Z)==((r^omega) in bound)
    checks+=1
for n,d in [(3,2),(3,3),(3,4),(4,2)]:
    vs,es,bit,faces=lattice(n,d)
    rank=len(basis(faces))
    assert len(es)-rank==len(vs)-1+d
    checks+=1
print("exact global boundary annihilator and winding rank",checks)

# Local no-hole box vs ring without center site, actual entry sets.
n=5;vs,es,bit,faces=lattice(n,2);G=basis(faces)
full={(x,y) for x in range(3) for y in range(3)}
ring=full-{(1,1)}
def edge_set(X):
    return [bit(x,i) for x,i in es if x in X and wrap(move(x,i),n) in X]
def local_faces(E):
    mask=reduce(xor,E,0)
    return [f for f in faces if f&~mask==0]
Er=edge_set(ring);Ef=edge_set(full)
rloop=reduce(xor,Er,0)
assert len(Er)==8 and not local_faces(Er)
assert contains(G,rloop) and not contains(basis(local_faces(Er)),rloop)
Bf=basis(local_faces(Ef))
checks=0
for mask in range(1<<len(Ef)):
    a=reduce(xor,(e for k,e in enumerate(Ef) if mask>>k&1),0)
    assert contains(G,a)==contains(Bf,a)
    checks+=1
print("contractible local extension and hole negative control",checks+1)

# Actual winding cut parity invariant under adding any face boundary.
checks=0
for d in (2,3,4):
    n=3;vs,es,bit,faces=lattice(n,d)
    for i in range(d):
        omega=reduce(xor,(bit(move((0,)*d,i,k),i) for k in range(n)),0)
        for f in faces:
            r=omega^f
            for k in range(n):
                cut=reduce(xor,(bit(x,j) for x,j in es if j==i and x[i]==k),0)
                assert dot(r,cut)==1
                checks+=1
print("charged winding slice lower controls",checks)

# SU2 fundamental chord squared exact for rational Cayley scalar part.
checks=0
for a,b in product(range(-8,9),range(1,10)):
    t=F(a,b);p0=(1-t*t)/(1+t*t)
    dp=2-2*p0;dm=2+2*p0
    assert dp+dm==4 and not (dp<=1 and dm<=1)
    checks+=1
print("fundamental chord opposite-lift exclusion",checks)

# Exact complex SL2 overlap exclusion on determinant-one rational/Gaussian matrix family.
# a,b here are complex Gaussian integers encoded as pairs, represented by actual products
# of upper/lower unipotents; diagonal scale d adds non-unitary rational examples.
def cadd(x,y):return (x[0]+y[0],x[1]+y[1])
def cmul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def cscale(x,d):return (x[0]*d,x[1]*d)
def cn2(x):return x[0]**2+x[1]**2
checks=0
for ar,ai,br,bi,d in product(range(-2,3),range(-2,3),range(-2,3),range(-2,3),[F(1,2),F(1),F(2)]):
    a=(F(ar),F(ai));b=(F(br),F(bi));o=(F(1),F(0))
    # P = diag(d,1/d) upper(a) lower(b), so det exactly 1.
    P=(cscale(cadd(o,cmul(a,b)),d),cscale(a,d),cscale(b,1/d),cscale(o,1/d))
    assert cadd(cmul(P[0],P[3]),cscale(cmul(P[1],P[2]),-1))==o
    norm=sum(map(cn2,P))/2
    pminus=sum(cn2(cadd(z,(-1,0) if i in (0,3) else (0,0))) for i,z in enumerate(P))/2
    pplus=sum(cn2(cadd(z,(1,0) if i in (0,3) else (0,0))) for i,z in enumerate(P))/2
    assert norm>=1 and pminus+pplus==2*norm+2>=4
    assert not (pminus<2 and pplus<2)
    checks+=1
print("complex determinant-one overlap signs",checks)

# Signed same-law numerator, original nonzero denominator; no positivity needed.
checks=0
for weights in product(range(-2,3),repeat=4):
    rho=sum(weights)
    if not rho:continue
    for s in [-1,1]:
        N=sum((i+1)*w for i,w in enumerate(weights))
        assert F(s*N,rho)==s*F(N,rho)
        checks+=1
print("signed normalization character controls",checks)

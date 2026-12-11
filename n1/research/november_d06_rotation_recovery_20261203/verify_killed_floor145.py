"""Actual finite quaternion star, source hashes, cap geometry and exact radial algebra."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
import sys
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
roots=([Path(sys.argv[1]),Path(sys.argv[1])/scope] if len(sys.argv)>1 else [])+[here,here.parent/'r144_leads/replay_repo'/scope]
pins={'good_domain141.md':'bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0','local_center_decoder_candidate.md':'fee7d7d66e272429b4f7a2557150679673f9e5ca','local_center_decoder_six_addendum.md':'53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4'}
for n,h in pins.items():
    assert any(sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest()==h for p in roots if (p/n).is_file() for s in [(p/n).read_bytes()])
zero=F(0);one=F(1);ident=(one,zero,zero,zero)
def mul(p,q):
    a,b,c,d=p;x,y,z,w=q
    return a*x-b*y-c*z-d*w,a*y+b*x+c*w-d*z,a*z-b*w+c*x+d*y,a*w+b*z-c*y+d*x
def inv(p):return (p[0],)+tuple(-t for t in p[1:])
def root(j):
    # rational unit quaternions from stereographic projection
    u=tuple(F((j*(2*k+1)+k*k+3)%13-6,7) for k in range(1,4))
    r=sum(x*x for x in u)
    return ((1-r)/(1+r),)+tuple(2*x/(1+r) for x in u)
basis=[tuple(F(int(i==j)) for i in range(4)) for j in range(4)]
def coordshift(x,j,sg,N):
    y=list(x);y[j]=(y[j]+sg)%N;return tuple(y)
def faces(x,j,N):
    return [(x,min(j,k),max(j,k)) for k in range(4) if k!=j]+[(coordshift(x,k,-1,N),min(j,k),max(j,k)) for k in range(4) if k!=j]
def read(x,j,k,links,N):
    return mul(mul(links(x,j),links(coordshift(x,j,1,N),k)),mul(inv(links(coordshift(x,k,1,N),j)),inv(links(x,k))))[0]

nst=nflat=0
for N in (4,8,12):
    for x in (tuple([0]*4),tuple([N-1]*4)):
        for j in range(4):
            S=faces(x,j,N); assert len(set(S))==6
            def staple(q,flat):
                def U(y,k):
                    if (x,j)==(y,k):return q
                    return ident if flat else root(sum(a*b for a,b in enumerate(y,1))+k*7)
                return sum(read(y,i,k,U,N) for y,i,k in S)
            h=[staple(b,False) for b in basis]
            assert sum(t*t for t in h)<=36
            for p in range(12):
                q=root(p)
                assert sum(t*t for t in q)==1
                assert staple(q,False)==sum(u*v for u,v in zip(h,q));nst+=1
                assert staple(q,True)==6*q[0];nflat+=1
                assert not (staple(q,False)>0 and staple(tuple(-t for t in q),False)>0)
# radial algebra underlying the Cauchy bound, endpoint singularity controlled by
# integ. (1-u)^(-3/2). Exact derivative identity for 2/sqrt(1-u), with sqrt(1-u)=s.
nrad=0
for s in [F(i,32) for i in range(1,33)]:
    u=1-s*s
    assert 1-u*u==(1-u)*(1+u)
    assert s**2<=1-u*u<=2*s**2
    assert (1-u*u)**3>=s**6
    assert (-2/s**2)*(-1/(2*s))==1/s**3
    nrad+=1
# Exactly integrate a finite weighted Cauchy surrogate using rational edge weights.
nw=0
for k in range(3,30):
    n=16;w=[(1+F(k,n))**i*(1-F(i,n)**2) for i in range(n)]
    a=[1-F(i,n)**2 for i in range(n)];g=[F((i*i+2*k)%7-3,7) for i in range(n)]
    j=sum(w[i]*sum(1/(a[s]*w[s]) for s in range(i)) for i in range(n))
    assert sum(w[i]*sum(g[:i])**2 for i in range(n))<=j*sum(a[i]*w[i]*g[i]**2 for i in range(n))
    assert F(5,2)<k # derivative log(exp(k) k^-5/2) positive
    nw+=1
print(f'{len(pins)} source blobs; {nst} actual six-plaquette quaternion staples and {nflat} flat-exterior sharp cap checks; {nrad} exact radial algebra and {nw} positive-weight finite Cauchy tests. No continuum or physical gap inferred from finite checks.')

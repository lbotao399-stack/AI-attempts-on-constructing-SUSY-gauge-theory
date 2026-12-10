"""R120 exact clock, physical source and multiscale arithmetic checks; no fitted inputs."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product,combinations_with_replacement
from math import prod

def cheb(c,n):
    u,v=F(1),c
    for _ in range(n):
        u,v=v,2*c*v-u
    return u

cycles=cont=0
for N in (12,24,36):
    for q in (F(1,9),F(2,3),F(97,100),F(1)):
        # All cos(u) below represent bona fide grid frequencies.
        zz=[]; fft=[]
        for c in map(F,(1,F(1,2),0,F(-1,2),-1)):
            r=2-2*c
            t=[(q**i+q**(N-i)) if q<1 else F(1) for i in range(N)]
            g=sum(x*cheb(c,i) for i,x in enumerate(t))
            target=((1-q**N)*(1-q*q)/((1-q)**2+q*r) if q<1
                    else (N if r==0 else 0))
            assert g==target
            cycles+=1; zz.append(r); fft.append(g)
        for i,j in product(range(5),repeat=2):
            if i>=j: continue
            # Stand-in for unknown true t=0 coefficient, not asserted positive.
            add=F(-17,3)
            assert add+fft[i]-(add+fft[j])==fft[i]-fft[j]>=0
            if q<1:
                s=(1-q)**2/q; w=(1-q*q)*(1-q**N)/q
                assert fft[i]-fft[j]==w*(zz[j]-zz[i])/((s+zz[i])*(s+zz[j]))
            cont+=1

# Genuine four-dimensional free flat Wilson operator (not the interacting ensemble).
# Q(sqrt2) arithmetic for the all-AP 4^4 torus; one adjoint Majorana,
# r=1 conventions. Use independent flat denominator and momentum-shift pair sum.
Z=(F(0),F(0)); I=(F(1),F(0))
@lru_cache(None)
def plus(x,y):return x[0]+y[0],x[1]+y[1]
@lru_cache(None)
def neg(x):return -x[0],-x[1]
@lru_cache(None)
def times(x,y):return x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
@lru_cache(None)
def inv(x):
    d=x[0]**2-2*x[1]**2
    return x[0]/d,-x[1]/d
def positive(x):
    a,b=x
    if a==0:return b>0
    if b==0:return a>0
    if a>0 and b>0:return True
    if a<0 and b<0:return False
    return (a*a>2*b*b) if a>0 else (2*b*b>a*a)
cos_sign=(1,-1,-1,1)
sin_sign=(1,1,-1,-1)
labels=list(product(range(4),repeat=4))
slabs={}
for k in labels:
    M=(F(4)-F(1,7),-F(sum(cos_sign[v] for v in k),2))
    den=plus(times(M,M),(F(2),F(0))) # sum sin^2=2
    ds=inv(den)
    slabs[k]=(times(M,ds),*(times((F(0),F(sin_sign[v],2)),ds) for v in k))
vals={}
for orb in combinations_with_replacement(range(3),4):
    trace=Z
    for k in labels:
        u=slabs[k]; v=slabs[tuple((a+b)%4 for a,b in zip(k,orb))]
        tr=times(u[0],v[0])
        for x,y in zip(u[1:],v[1:]): tr=plus(tr,neg(times(x,y)))
        trace=plus(trace,tr)
    vals[orb]=times((F(-6,4**4),F(0)),trace)
def val(k):return vals[tuple(sorted(min(j,4-j) for j in k))]
total=0; strict=0
for k in labels:
    for j in range(4):
        lower=list(k)
        if lower[j] >=2:continue
        lower[j]+=1; delta=plus(val(k),neg(val(lower)))
        assert delta==Z or positive(delta)
        total+=1;strict+=int(positive(delta))
assert strict>0

# Positive multidimensional fixture with spectator-dependent contacts; no assertion
# of an actual Wilson spectral representation for this separate arithmetic test.
@lru_cache(None)
def chi(v):
    return sum(prod(F(1,1+d*x*x) for x in v) for d in (1,4,9))+sum(F(1,2+x*x) for x in v)
path=conic=0
for n1,n2,n3 in product(range(5),repeat=3):
    waves=[1,2,4,8,16]; paths=[(int(w*n1/4),int(w*n2/4),int(w*n3/4)) for w in waves]
    tot=0
    for t,p in zip(waves,paths):
        left=chi((t,*p)); right=chi((2*t,*p)); assert left>=right
        tot+=left-right
    assert tot<=chi((waves[0],*paths[0]))-chi((2*waves[-1],*paths[-1]))
    path+=1
for W in (1,2,4,8):
    for p in product((0,W,2*W,3*W,4*W),repeat=3):
        d=1+sum(bool(x) for x in p)
        diff=chi((W,*p))-chi((2*W,*p))
        assert 0<=diff<=chi((W,)*d+(0,)*(4-d))-chi((4*W,)*d+(0,)*(4-d))
        conic+=1
# Exact coupling for non-geometrically related K_j+1, including all faces.
K=[0,2,3,6,9]; P=420
hist=0
for a,b in zip(K,K[1:]):
    A=[i*(a+1)//P for i in range(P)];B=[i*(b+1)//P for i in range(P)]
    assert all(x<=y for x,y in zip(A,B))
    assert len(set(A.count(m) for m in range(a+1)))==1
    assert len(set(B.count(m) for m in range(b+1)))==1
    hist+=P
print(f'{cycles} exact cyclic Matsubara sums; {cont} contact-canceling clock drops; '
      f'{total} all-AP flat-Wilson additive Hessian axial checks ({strict} strict); '
      f'{path} anisotropic dyadic chains; {conic} same-face diagonal brackets; '
      f'{hist} monotone uniform-grid pairs.')

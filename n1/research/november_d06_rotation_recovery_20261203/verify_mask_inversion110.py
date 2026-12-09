#!/usr/bin/env python3
"""Exact finite mask and conditional covariance identities, not an actual QFT proof."""
from fractions import Fraction as F
from itertools import product
from random import Random

# Real exact Fourier on (Z/2)^d, inverse-mask norm and product inequality.
def fw(v):
    n=len(v); a=list(v); k=1
    while k<n:
        for i in range(0,n,k*2):
            for j in range(i,i+k):
                x,y=a[j],a[j+k]; a[j]=x+y; a[j+k]=x-y
        k*=2
    return [x/n for x in a]
def wnorm(v): return sum(abs(x) for x in fw(v))
rng=Random(110); ntest=0
for n in (8,16,32,64):
    for i in range(32):
        good=rng.randrange(n//2+1,n+1)
        mask=[F(0)]*n
        for x in rng.sample(range(n),good): mask[x]=F(1)
        p=F(good,n)
        w=[sum(mask[x]*mask[x^h] for x in range(n))/n for h in range(n)]
        wh=fw(w); mh=fw(mask)
        assert wh==[m*m for m in mh]
        assert min(w)>=2*p-1
        assert wh[0]==p*p and sum(wh)==p and min(wh)>=0
        inv=[1/x for x in w]
        assert all(x*y==1 for x,y in zip(w,inv))
        assert wnorm(inv)<=1/(p*(2*p-1))
        if p>=F(9,10): assert wnorm(inv)<=2
        f=[F(rng.randrange(-8,9),7) for x in range(n)]
        assert wnorm([x*y for x,y in zip(f,inv)])<=wnorm(f)*wnorm(inv)
        ntest+=1

# Cyclic actual torus Z4^2. Gaussian-rational complex normalized Fourier, exact.
G=list(product(range(4),repeat=2)); mlen=len(G)
def add(x,y): return tuple((a+b)%4 for a,b in zip(x,y))
idx={x:i for i,x in enumerate(G)}
def dft(v):
    out=[]
    for k in G:
        re=F(0); im=F(0)
        for h,val in zip(G,v):
            q=(-sum(a*b for a,b in zip(k,h)))%4
            if q==0: re+=val
            elif q==1: im+=val
            elif q==2: re-=val
            else: im-=val
        out.append((re/mlen,im/mlen))
    return out
def magupper(a):
    # inverse w is even, so coefficients are exactly real in this fixture.
    assert all(y==0 for _,y in a)
    return sum(abs(x) for x,_ in a)
def rotations(x):
    a,b=x
    return ((a,b),((-b)%4,a),((-a)%4,(-b)%4),(b,(-a)%4))
cyclic=0
for _ in range(100):
    mask=[F(1)]*mlen
    for i in rng.sample(range(mlen),rng.randrange(1,mlen//2)): mask[i]=0
    p=sum(mask)/mlen
    w0=[sum(mask[idx[x]]*mask[idx[add(x,h)]] for x in G)/mlen for h in G]
    w=[sum(w0[idx[r]] for r in rotations(h))/4 for h in G]
    a=dft(w)
    assert all(i==0 and r>=0 for r,i in a)
    assert a[0][0]==p*p and sum(r for r,_ in a)==p
    mft=dft(mask)
    for k,(r,i) in zip(G,dft(w0)):
        u,v=mft[idx[k]]
        assert i==0 and r==u*u+v*v
    winv=[1/x for x in w]
    assert magupper(dft(winv))<=1/(p*(2*p-1))
    cyclic+=1

# Actual *finite analogue*: full centered q contains a common collar mean
# plus independent cell/site variables. True local observations disclose half
# a variable. The score T is centered conditionally on common collar. Build
# covariance matrices exactly via independent scalar basis, then apply mask.
# Variables: global X, independent local f, independent local post-observation noise.
# q = X + U_x + Z_x ; H q=X+U_x ; T=2U_x+Y_x; D=-2A Hq + T.
# Residual Z and all T cross terms are local, and D's common mean survives.
n=24; A=F(15,4)
# One or more omitted anchors per several irregular cells: p=.875
# use fine distance on cyclic toy. Represent diagonal local kernels explicitly.
mask=[F(int(x not in {0,8,17})) for x in range(n)]
p=sum(mask)/n
w=[sum(mask[x]*mask[(x+h)%n] for x in range(n))/n for h in range(n)]
assert p>F(1,2)
C=[]; DD=[]; local=[]
for x,y in product(range(n),repeat=2):
    d=F(x==y)
    cf=1+2*d
    ch=1+d
    tt=5*d
    dtd=-(2*A)*2*d+5*d # Cov(D_x,T_y)
    dd=(2*A)**2*ch+tt-(2*A)*4*d
    lr=d+(tt-2*dtd)/(4*A*A)
    v=mask[x]*mask[y]
    C.append(v*cf); DD.append(v*dd); local.append(v*lr)
    assert v*cf==v*dd/(4*A*A)+v*lr
    if x!=y: assert v*lr==0
for h in range(n):
    avg=lambda v:sum(v[x*n+(x+h)%n] for x in range(n))/n
    mc,md,ml=map(avg,(C,DD,local))
    assert mc/w[h]==1+2*(h==0)
    assert mc/w[h]==md/(4*A*A*w[h])+ml/w[h]
# An arbitrary angular pairing is exactly restored, not approximated by p~1.
psi=[F(h*(h-7),13) for h in range(n)]
lhs=sum(psi[h]*(1+2*(h==0)) for h in range(n))
rhs=sum(psi[h]*(sum(DD[x*n+(x+h)%n]/(4*A*A)+local[x*n+(x+h)%n]
                  for x in range(n))/n)/w[h] for h in range(n))
assert lhs==rhs
print(f'PASS: {ntest} exact Walsh-Fourier autocorrelation/inverse-product estimates, {cyclic} exact Z4² rotated autocorrelations, {n*n} conditional Gram/locality identities and {n} exact all-anchor restored pairings.')

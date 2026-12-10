"""Independent R127 screw/sector analytic audit. Finite checks test only the stated algebra."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations,product
from pathlib import Path
from hashlib import sha1
wd=Path(__file__).resolve().parent
for r,n,s in [(99,'mass_joint_momentum_candidate.md','db41d6055454f613ec7cf72b7c08b347f4f2d4ec'),(104,'spectral104_candidate.md','79d73d2dbc77ab897433e86002953679051fe40a'),(126,'transverse126.md','52d875857ae6831d2d89666d80f4e6a7a3fdc942')]:
    p=next(z for z in (wd/n, wd.parent/f'r{r}_research'/n) if z.exists());x=p.read_bytes();assert sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()==s
# Return both integer section coordinates and the physical AP sign after direction.
def step(x,i,sg,d,N):
    y=list(x);y[i]+=sg;wr,y[0]=divmod(y[0],N)
    a=wr
    for s in range(3):
        w,y[s+1]=divmod(y[s+1]+wr*d[s],N);a+=w
    return tuple(y), (-1 if a%2 else 1)
N=6;cnt=0
for d in [(1,-2,5),(7,-7,2),(1+N,-2,5)]:
    for x in product(range(N),repeat=4):
        for i in range(4):
            y,c=step(x,i,1,d,N);z,e=step(y,i,-1,d,N);assert z==x and c*e==1
            for j in range(i):
                l,pr=step(y,j,1,d,N);w,qr=step(x,j,1,d,N);v,rr=step(w,i,1,d,N)
                assert l==v and c*pr==qr*rr
                cnt+=1
        if x[0]==N-1:
            for j in (1,2,3):
                # A seam-crossing plaquette is a translated gauge plaquette; moving
                # only spin labels would not even return the same transverse endpoint.
                y,_=step(x,0,1,d,N);z,_=step(y,j,1,d,N)
                assert z[j]==(x[j]+d[j-1]+1)%N
# Pure geometry of allowed point-group orbits: include even and odd external
# character classes, N even, not an assertion of multiplets at physical eigenvalues.
norbits=0
for N in [2,4,6,8]:
    G=list(product(range(N),repeat=3)); seen=set()
    for p in G:
        for perm in permutations(range(3)):
            for sig in product([1,-1],repeat=3):
                d=tuple((sig[i]*p[perm[i]]-p[i])%N for i in range(3))
                assert sum(d)%2==0;seen.add(d);norbits+=1
    assert seen=={d for d in G if sum(d)%2==0}
    for d in seen:
        J=[i for i in range(3) if d[i]%2]
        if not J:
            p=tuple(-n//2 for n in d);rp=tuple(-z for z in p)
        else:
            i,j=J;l=3-i-j;p=[0,0,0];p[i]=-(d[i]+d[j])//2;p[j]=p[i]+d[i];p[l]=-d[l]//2
            rp=[0,0,0];rp[i]=p[j];rp[j]=-p[i];rp[l]=-p[l]
        assert tuple((z-t)%N for z,t in zip(rp,p))==d
# First-axis unitary site-seam Schatten step, no positivity of a translated trace.
def mm(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def adj(A):return list(zip(*A))
def fourth(A):
    T=mm(adj(A),A);return tr(mm(T,T))
U0=[[1,0,0],[0,1,0],[0,0,1]]
U1=[[0,1,0],[0,0,1],[1,0,0]]
U2=[[-1,0,0],[0,-1,0],[0,0,1]]
count=0; neg=0
for seed in range(37):
    As=[[[((1+seed+2*j+i*l+i*i+j*i+3*l+4*j*l)%9)-4 for l in range(3)] for i in range(3)] for j in range(4)]
    A=mm(mm(As[0],As[1]),mm(As[2],As[3]));rhs=1
    for a in As:rhs*=fourth(a)
    for U in [U0,U1,U2]:
        x=tr(mm(A,U));assert x**4<=rhs;neg+=x<0;count+=1
assert neg
N=4;G=list(product(range(4),repeat=3));z=(0,0,0);shift=(2,0,0)
def add(x,y):return tuple((a+b)%4 for a,b in zip(x,y))
def sub(x,y):return tuple((a-b)%4 for a,b in zip(x,y))
Z4=((1,0),(0,1),(-1,0),(0,-1))
def chi(d,x):return Z4[sum(a*b for a,b in zip(d,x))%4]
def ca(a,b):return(a[0]+b[0],a[1]+b[1])
def cm(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cs(c,a):return(c*a[0],c*a[1])
def cj(a):return(a[0],-a[1])
def su(v):
    a=(0,0)
    for t in v:a=ca(a,t)
    return a
def mod(a):return a[0]**2+a[1]**2
# Sharp near positivity example; translated maximum can exceed zero until repair.
mu={z:F(49,100),shift:F(51,100)};eps=F(1,50)
phi={d:su(cs(w,chi(d,l)) for l,w in mu.items()) for d in G}
assert min(x for x,y in phi.values())==-eps and all(y==0 for x,y in phi.values())
nrep=0;sharp=False
for I0 in [[z],[z,(1,0,0)],G[::3],G[1:17],G[1:24:3],G]:
    I=set(I0);f={l:F(len(I&{add(j,l) for j in I}),len(I)) for l in G}
    c={d:F(mod(su(chi(d,l) for l in I)),64*len(I)) for d in G}
    assert sum(c.values())==1 and all(v>=0 for v in c.values())
    b0=sum(mu[l]*f[l] for l in mu)
    for k in G:
        b1=sum(mu[l]*f[sub(l,k)] for l in mu)
        t=sum(c[d]*phi[d][0]*(1-chi(d,k)[0]) for d in G)
        assert t==b0-b1 and b1-b0<=eps*(1-f[k])
        if b1-b0==eps and k!=z:sharp=True
        nrep+=1
assert sharp
# Exact Fourier frames on a genuine simultaneous translation representation,
# with noncommuting, symmetry-translated localized Hermitian anchors.
mom=[(2,0,0),(0,0,0),(1,0,0),(3,1,0),(1,2,0),(1,1,0),(0,3,0)]
D=len(mom);O=[[((i+1)*(j+1))%5-2 for j in range(D)] for i in range(D)]
@lru_cache(None)
def ax(x,i,j):return cs(O[i][j],chi(sub(mom[i],mom[j]),x))
@lru_cache(None)
def aq(k,i,j):
    # Unnormalized here by *8* (sqrt(|G|)); physical A_k = below /8.
    v=su(cm(cj(chi(k,x)),ax(x,i,j)) for x in G)
    assert v==((64*O[i][j] if sub(mom[i],mom[j])==k else 0),0)
    return v
nframe=0
for i,j in product(range(D),repeat=2):
    for tag in [0,1]:
        if tag==0:
            left=su(cm(cj(aq(k,h,i)),aq(k,h,j)) for k in G for h in range(D))
            right=su(cm(cj(ax(x,h,i)),ax(x,h,j)) for x in G for h in range(D))
        else:
            left=su(cm(aq(k,i,h),cj(aq(k,j,h))) for k in G for h in range(D))
            right=su(cm(ax(x,i,h),cj(ax(x,j,h))) for x in G for h in range(D))
        assert left==cs(64,right);nframe+=1
la=list(map(F,['1','1','3/4','3/4','7/8','1/2','7/8']))
P=[v**N/sum(q**N for q in la) for v in la];hi={j for j,g in enumerate(mom) if g[0]!=0};Dhi=sum(P[j] for j in hi)
# For hard u=pi choose cutoff u0=pi/2 => hi=|k_tau|>=pi/2 on this grid.
cloc=max(sum(abs(v) for v in row) for row in O)**2
for threshold in map(F,['1','7/8','3/4','1/2','1/3']):
    box=G if threshold==1 else [k for k in G if k[1]!=2 and k[2]!=2]
    B=sum(P[i]*F(mod(aq(k,j,i)),64) for k in box if k[0]==2 for i,j in product(range(D),repeat=2)
          if threshold*la[i]<=la[j]<=la[i])/N**2
    assert B<=N*cloc*Dhi*(1+1/threshold**N)
print(f'PASS 3 physical parent source pins; {cnt} signed screw AP elementary square closures at three misaligned shifts; {norbits} complete even-momentum signed permutations, constructive parity sharpness, {count} mixed unitary-seam Holder guards, {nrep} sharp repaired Fourier windows, {nframe} exact noncommuting two-order Parseval matrix entries and five thermal carrier windows.')
# Native seam difference coefficients independently generated by convolution.
from math import comb
a={0:F(1)}
for m in range(1,10):
    a={j:a.get(j,0)-F(1,2)*(a.get(j-1,0)+a.get(j+1,0)) for j in range(-m,m+1)}
    assert all(w==F((1 if j%2==0 else -1)*comb(2*m,j+m),2**m) for j,w in a.items())
    assert sum(a.values())==0 and sum(w for w in a.values() if w>0)==2**(m-1)
    for l in range(4):
        assert sum(w*Z4[(j*l)%4][0] for j,w in a.items())==(1-Z4[l][0])**m
    # One-sided lift relative errors 0<= e_j <=epsilon: sharper 2^(m-1).
    for shift_ in range(5):
        p={j:F((j*j+shift_*j+11)%7,6) for j in a}
        assert abs(sum(p[j]*a[j] for j in a))<=2**(m-1)
    assert sum(a[j]*int(a[j]>0) for j in a)==2**(m-1)
print('PASS 9 exact signed-seam stencils, 36 native characters, 45 lifted-price checks and sharp one-sided binomial error.')

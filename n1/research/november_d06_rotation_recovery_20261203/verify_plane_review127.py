"""Independent exact transfer, graph-expansion and partial Fourier checks for R127.
Tests a non-product two-parameter spectral fixture; proof does not use joint RP.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product
from math import comb

here=Path(__file__).resolve().parent
pins={
'r125_research/fsum125.md':'3574ea0e2fa377bf45cc2790413b03ce811d15f9',
'r126_research/clock126.md':'aad9083e3743290b66cdbf5f28c00be2fcf77dfd',
'r126_research/transverse126.md':'52d875857ae6831d2d89666d80f4e6a7a3fdc942',
'r123_research/gate123.md':'c53d66161dbd8bcf0feae3b930ba43552916b1ed',
'r126_research/strand126.md':'fe5dcc548e258e2e7fdee27c526aa12cb5ed6765'}
for p,h in pins.items():
    f=here/Path(p).name
    if not f.is_file(): f=here.parent/p
    raw=f.read_bytes();assert sha1(('blob %d\0'%len(raw)).encode()+raw).hexdigest()==h

def ker(n,q,x):
    if q==1:return Q(2*n*(x==0))
    return (1-q**n)*(1-q*q)*(4-x)/(((1-q)**2+q*x)*(1+q)**2)

def spectra(n):
    cos={4:[1,0,-1,0],6:[1,Q(1,2),Q(-1,2),-1,Q(-1,2),Q(1,2)]}[n]
    xs=[2-2*v for v in cos]
    # Build two separate positive axial certificates; coefficient on (b,b) is negative.
    a=[1+ker(n,Q(1,3),x) for x in xs]; b=[1+ker(n,Q(4,5),x) for x in xs]
    u=[ker(n,Q(1),x) for x in xs];coef=min(a[i]/b[i] for i in range(n))/3
    A=[[a[r]*a[t]+b[r]*a[t]+a[r]*b[t]-coef*b[r]*b[t]+u[r]*u[t]
          for t in range(n)] for r in range(n)]
    assert all(a[k]-coef*b[k]>0 for k in range(n))
    assert all(A[r][t]==A[t][r] for r,t in product(range(n),repeat=2))
    assert all(0<=A[r][t]<=A[0][0] for r,t in product(range(n),repeat=2))
    N=Q(n); dd=lambda x:min(x,n-x)
    R=[tuple(i for i in range(n) if dd(i)<=dd(r)) for r in range(n)]
    eps=Q(1,7)
    D=max(sum(A[i][j] for i,j in product(R[r],R[t]))/(N*N)/(len(R[r])*len(R[t])/(N*N)+eps)
           for r,t in product(range(n),repeat=2))
    exact=0
    for r,t in product(range(n),repeat=2):
        z=sum(A[i][j] for i,j in product(R[r],R[t]))/(N*N)
        area=Q(len(R[r])*len(R[t]),n*n)
        assert z >= area*A[r][t] and A[r][t]<=D*(1+eps/area)
        assert area==Q(min(n,1+2*dd(r))*min(n,1+2*dd(t)),n*n)
        if area>=eps:assert A[r][t]<=2*D
        exact+=1
    # Real normalized block including b=N, complex profiles via paired sines/cosines.
    C=[sum(A[r][t]*cos[(r*x)%n]*cos[(t*y)%n] for r,t in product(range(n),repeat=2))/(N*N)
       for x,y in product(range(n),repeat=2)]
    for l in range(1,n+1):
        f=[Q(1,l) if i<l and j<l else Q(0) for i,j in product(range(n),repeat=2)]
        src=sum(f[n*i+j]*f[n*k+m]*C[n*((i-k)%n)+(j-m)%n]
                for i,j,k,m in product(range(n),repeat=4))
        assert sum(i*i for i in f)==1 and 0<=src<=A[0][0]
        if l==n:assert src==A[0][0]
    return exact,n

# High-temperature/flux expansion on an actual toroidal 3x3 plane. Every parity
# class is paired with its translate by a source path. Use integers for t=(h/l).
def flux_plane():
    n=3;V=n*n;edges=[(n*i+j,n*((i+1)%n)+j) for i,j in product(range(n),repeat=2)]
    edges += [(n*i+j,n*i+(j+1)%n) for i,j in product(range(n),repeat=2)]
    m=len(edges); parity=[1<<a ^ 1<<b for a,b in edges]
    # Gray traversal independent of the primal spin-configuration enumeration.
    counts=[[0]*(m+1) for _ in range(1<<V)]
    prev=synd=0
    for k in range(1<<m):
        w=k^(k>>1)
        if k:synd ^= parity[(prev^w).bit_length()-1]
        counts[synd][w.bit_count()]+=1
        prev=w
    assert sum(counts[0])==1<<(m-V+1)
    assert all(sum(row) in (0,1<<(m-V+1)) for row in counts)
    num=0
    for d in (Q(1,3),Q(1,2**8),Q(1,n**8)):
        h=(1-d)/(1+d)
        pc=lambda row:sum(v*h**j for j,v in enumerate(row))
        Z=pc(counts[0])
        for t in range(V):
            c=pc(counts[1^(1<<t)])/Z
            assert 0<=c<=1
            if 2*m*d<1:
                assert 1-c<=2*m*d/(1-m*d)
            # independent primal spin counting to check the flux/conjugate source, not period N assumption.
            a=b=0;wgt=[d**j for j in range(m+1)]
            for s in range(1<<V):
                w=wgt[sum(((s>>i)^(s>>j))&1 for i,j in edges)]
                b+=w;a+=(-1 if ((s^(s>>t))&1) else 1)*w
            assert a/b==c
            num+=1
    return num

# Rational lower bounds for native z-vs-delta^2 (trig is handled by analytical
# inequalities). Test the worst comparison on real parts in the holomorphic disk:
# Re X >= (1/100) delta², X_ref <=delta², 4-X_ref >=1, |4-X_complex|<=8.
cmp=0
for d,q in product((Q(1,256),Q(1,8),Q(1,3),Q(1)),(Q(0),Q(1,7),Q(19,20),Q(100000,100001))):
    g=(1-q)**2
    assert (g+q*d*d)<=100*(g+q*d*d/100)
    for xref in (d*d/8,d*d/2,d*d):
        assert 8*(g+q*xref)<=800*(4-xref)*(g+q*d*d/100)
        cmp+=1
# Discrete dyadic SBP counting majorant, no continuum sums.
dy=0
for k in range(3,11):
    n=2**k;S=[Q(1,2**j) for j in range(k+1)]
    for h in (0,1,n//8,n//3,n//2):
        assert sum(d/(1+h*d)**3 for d in S)<=Q(8,1+h)
        for g in (0,2,n//4,n//2):
            su=sum(d*e/(1+max(d*h,e*g))**6 for d,e in product(S,repeat=2))
            assert su <= Q(64,(1+h)*(1+g))
            dy+=1
print('PASS: 5 actual source pins;',sum(spectra(n)[0] for n in (4,6)),
      'native two-axis rectangles including Nyquist and ties, 10 exact block/total-plane quadratic forms;',
      flux_plane(),'exact periodic Ising disorder-source flux expansions vs direct spin sums;',
      cmp,'rational complex-denominator majorants and',dy,'dyadic pricing guards.')

# In Q[z]/(z^N-1): folded geometric ARC with fixed guard d and both actual
# endpoints. The complex-extension denominator guard is algebra after using
# the offzero disk bound. Includes q=1: only off-zero Fourier evaluations.
fold=0
for n in (12,18,32,46):
 for d in (1,2,3,4):
  K=n-2*d+1
  for q in (Q(0),Q(1,9),Q(7,8),Q(199,200),Q(1)):
   arc=[Q(0)]*n
   for j in range(K):arc[(d+j)%n]+=q**j
   rhs=[Q(0)]*n;rhs[d%n]+=1;rhs[(d-(2*d-1))%n]-=q**K
   assert [arc[t]-q*arc[(t-1)%n] for t in range(n)]==rhs
   G=sum(q**j for j in range(K))
   sep=[arc[t]+arc[-t%n] for t in range(n)]
   assert sum(sep)==2*G
   for δ in (Q(1,100),Q(1,3),Q(1)):
    assert (1-q**K)+(2*d-1)*δ <= (2*d-1)*G*(1-q+δ)
   fold+=1

# 4D block factorization used for the true sign-indefinite connected kernel.
# Do not identify denominators arising from different geometric transfers.
guards=0
for k in (3,5,7):
 n=2**k
 scale=[Q(1,2**j) for j in range(k+1)]
 for h in ((0,0,0,0),(1,2,3,4),(n//2,0,n//2,n//4),(0,0,n//2,n//2),(n//3,)*4):
  for ds in product(scale,repeat=4):
   fac=[1+d*x for d,x in zip(ds,h)]
   assert max(fac)**4 >= fac[0]*fac[1]*fac[2]*fac[3]
   guards+=1
print(f'PASS {fold} actual finite folded forward/return polynomial and odd cumulative pricing fixtures; {guards} four-axis dyadic domination guards.')

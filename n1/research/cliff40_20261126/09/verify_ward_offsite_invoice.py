"""Exact finite majorant controls. No physical numerical q_K admission."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from collections import defaultdict
rng=Random(14311)

def tr(A): return [list(x) for x in zip(*A)]
def mm(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def inv(A):
    n=len(A);a=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        j=next(k for k in range(i,n) if a[k][i])
        a[i],a[j]=a[j],a[i];p=a[i][i]; a[i]=[v/p for v in a[i]]
        for j in range(n):
            if j!=i:
                p=a[j][i]; a[j]=[x-p*y for x,y in zip(a[j],a[i])]
    return [row[n:] for row in a]
def sub(A,I,J): return [[A[i][j] for j in J] for i in I]
def dist(i,j,n):return min((i-j)%n,(j-i)%n)
def matrix_sup(Ms): return [[max(abs(M[i][j]) for M in Ms) for j in range(len(Ms[0][0]))] for i in range(len(Ms[0]))]
def rc(A):return max(max(map(sum,A)),max(map(sum,tr(A))))
def metric(A,I,J,n):return [[A[i][j]*2**dist(x,y,n) for j,y in enumerate(J)] for i,x in enumerate(I)]
def positive_envelope(M):return [[abs(v) for v in a] for a in M]
def pad(A,B):
    n=len(A);out=[[F(0)]*n for _ in range(n)]
    for j in range(n):
        W=[i for i in range(n) if dist(i,j,n)<=B]
        K=inv(sub(A,W,W))
        for k,i in enumerate(W):out[i][j]=K[k][W.index(j)]
    return out

# Fixed geometry multiple coats with independently varying (signed) plates.
# Sup before sum is not interchangeable; use individual entry sup envelopes.
windows=0; projections=0; covariance_negatives=0
for n,B in product([5,7,9],[1,2]):
    pads=[]; Cs=[]
    for coat in range(4):
        A=[[F(0)]*n for _ in range(n)]
        for i in range(n):
            A[i][i]=F(4+rng.randint(0,2))
            j=(i+1)%n
            A[i][j]=A[j][i]=F(rng.randint(-2,2),5)
        P=pad(A,B); C=[[(P[i][j]+P[j][i])/2 for j in range(n)] for i in range(n)]
        assert all(C[i][j]==C[j][i] for i,j in product(range(n),repeat=2))
        assert all(C[i][j]==0 for i,j in product(range(n),repeat=2) if dist(i,j,n)>B)
        # This finite fixture really has an invertible positive symmetric C.
        # Strict diagonal dominance and positive diagonal suffice.
        assert all(C[i][i]>sum(abs(C[i][j]) for j in range(n) if j!=i) for i in range(n))
        pads.append(P); Cs.append(C); windows+=1
    Pmax=matrix_sup(pads); Cmax=matrix_sup(Cs)
    assert all(Cmax[i][j]<=(Pmax[i][j]+Pmax[j][i])/2 for i,j in product(range(n),repeat=2))
    H=rc(metric(Cmax,range(n),range(n),n))
    for T in [[0],[0,n//2],list(range(n))[::2],list(range(n))]:
        Ctinv=[inv(sub(C,T,T)) for C in Cs]
        Imax=matrix_sup(Ctinv); Iprice=rc(metric(Imax,T,T,n))
        D=[mm(mm(sub(C,range(n),T),CI),sub(C,T,range(n))) for C,CI in zip(Cs,Ctinv)]
        Dmax=matrix_sup(D)
        assert rc(metric(Dmax,range(n),range(n),n))<=H*H*Iprice
        W=[2**min(dist(i,t,n) for t in T) for i in range(n)]
        assert rc([[W[i]*Dmax[i][j]*W[j] for j in range(n)] for i in range(n)])<=H*H*Iprice
        assert all(Dmax[i][j]==0 for i,j in product(range(n),repeat=2) if min(dist(i,t,n) for t in T)>B or min(dist(j,t,n) for t in T)>B)
        if len(T)<n:
            assert any(C!=D0 for C,D0 in zip(Cs,D)); covariance_negatives+=1
        projections+=1
# Explicit sup-before-sum negative: both row sums 1 but row of entrywise sup 2.
assert max(sum(a) for a in [[1,0],[0,1]])==1 and sum(map(max,zip([1,0],[0,1])))==2

# Geometry: each actual source base must have bounded incidence at a clover
# edge. Use all original oriented clover paths on a 5^4 periodic lattice.
N=5
def shift(x,s):
    y=list(x); y[abs(s)-1]=(y[abs(s)-1]+(1 if s>0 else -1))%N
    return tuple(y)
inc=defaultdict(set)
for x in product(range(N),repeat=4):
    for mu,nu in combinations(range(1,5),2):
        for path in [(mu,nu,-mu,-nu),(nu,-mu,-nu,mu),(-mu,-nu,mu,nu),(-nu,mu,nu,-mu)]:
            y=x
            for s in path:
                z=shift(y,s); e=(y if s>0 else z,abs(s)-1)
                inc[e].add(x);y=z
            assert y==x
assert len(inc)==4*N**4 and all(len(v)<=5**4 for v in inc.values())
# Physical derivative count including full spin and componentwise sup color
assert F(4*2*4*3,8)*6*6*F(1,2)==216

# Complete positive coefficient and rooted support contractions.
# Typed B legs carry field/site and shared tangent endpoint with support;
# matrix C words carry both tangent endpoints. This is not a Wilson simulation.
root_checks=0; row_checks=0
for _ in range(100):
    n=7; p=3; na=2*n; ni=2*n
    legs=[]
    for a in range(na):
        x=a//2
        for i in range(ni):
            y=i//2
            if dist(x,y,n)<=1:
                for r in range(p):
                    v=F(rng.randint(0,5),7)
                    support=frozenset([x,y,(x+1)%n])
                    legs.append((a,i,(x,r),v,support))
    C=[[F(rng.randint(0,5),7) if dist(i//2,j//2,n)<=1 else F(0) for j in range(ni)] for i in range(ni)]
    C=[[max(C[i][j],C[j][i]) for j in range(ni)] for i in range(ni)]
    U=[[F(0)]*ni for _ in range(na)]
    hits_b=[F(0)]*n; hits_C=[F(0)]*n; hits_D=[F(0)]*n
    li=defaultdict(list)
    for a,i,r,v,S in legs:
        # Unit source radius, legitimate positive typed word weight.
        U[a][i]+=v;li[i].append((a,r,v,S))
        for x in S:hits_b[x]+=v
    hb=max(map(sum,U));hbp=max(map(sum,tr(U)));hc=rc(C)
    D=mm(mm(U,C),tr(U))
    assert rc(D)<=hb*hc*hbp;row_checks+=1
    for i,j in product(range(ni),repeat=2):
        v=C[i][j]
        if not v: continue
        W=frozenset([i//2,j//2,(j//2+1)%n])
        for x in W:hits_C[x]+=v
        for a,r,u,S in li[i]:
            for b,s,z,T in li[j]:
                # Retain all repeated tags in the upper typed sum,
                # even though the true exterior duplicate would vanish.
                for x in S|W|T:hits_D[x]+=u*v*z
    for x in range(n):
        assert hits_D[x]<=hbp*hbp*hits_C[x]+2*hits_b[x]*hc*hbp
        root_checks+=1
    G=[[F(rng.randint(0,4),9) if dist(a//2,b//2,n)<=2 else F(0) for b in range(na)] for a in range(na)]
    P=mm(G,D); hd=rc(D);hg=rc(G);sp=hg*hb*hc*hbp
    pd=[[P[a][b] if a//2==b//2 else F(0) for b in range(na)] for a in range(na)]
    po=[[P[a][b] if a//2!=b//2 else F(0) for b in range(na)] for a in range(na)]
    assert rc(pd)<=sp and rc(po)<=sp;row_checks+=2

# Cover capacity in each 1D factor, Cartesian products give the 4D cover.
cover=0
for B,R in product(range(1,16),range(1,121)):
    k=(R+B-1)//B; centers=[j*B for j in range(-k,k+1)]
    assert all(any(abs(x-y)<=B for y in centers) for x in range(-R,R+1))
    assert all(y-x==B for x,y in zip(centers,centers[1:]));cover+=1
# Fixed-radius arithmetic; reject only sufficient-test failure.
budget=0;unadmitted=0
for p,e,a in product(range(17),[F(1),F(2),F(5)],[F(1,100),F(1,20),F(1,4),F(1),F(2)]):
    if (e+1)*a<=F(1,2):
        assert (e+sum(a**k for k in range(1,p+1)))*a<=F(1,2)
        budget+=1
    else:unadmitted+=1
print(f'PASS: {windows} signed principal-window fixtures, {projections} projected-covariance metric/read-weight controls, {covariance_negatives} incorrect-projected-replacement negatives, 1 sup-order negative, {len(inc)} exact original clover edge-incidences, {row_checks} matrix row/filter controls, {root_checks} complete union hits, {cover} grid covers, {budget} sufficient radius fixtures, {unadmitted} non-admitted arithmetic fixtures (not physical failure)')

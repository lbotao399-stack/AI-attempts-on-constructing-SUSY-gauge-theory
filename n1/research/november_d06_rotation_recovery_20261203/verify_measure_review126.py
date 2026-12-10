"""Independent exact posterior and center-quotient checks, no floating fits."""
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb
from random import Random
from hashlib import sha1
from pathlib import Path
root=Path(__file__).resolve().parent.parent
for name,h in [('r126_research/measure126.md','9fe80eb4818d57feb333a4c34c3a847d32db9e5c'),
 ('r125_research/adjoint125.md','7cd74e90af6ffe2787dbb6eddd4537012fc35ff5'),
 ('d06_r87/actual_scalar_source_entropy.md','ef917c7b875f30f4472b435d31505faea48424c1'),
 ('r107_research/lift_mgf_candidate.md','e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4')]:
    b=(root/name).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
# Strong data processing: exact positive semidefiniteness on all functions,
# not an estimate obtained by selecting a few preferred test functions.
def det(A):
    if not A:return Q(1)
    return sum((-1)**i*r*det([a[:i]+a[i+1:] for a in A[1:]]) for i,r in enumerate(A[0]))
rng=Random(1260); minors=0
for trial in range(120):
    n=3+(trial%2); m=4+(trial%3)
    p=[rng.randrange(1,8) for _ in range(n)]; pi=[Q(a,sum(p)) for a in p]
    raw=[[rng.randrange(0,9) if y else 1+(x==0) for y in range(m)] for x in range(n)]
    W=[[Q(a,sum(row)) for a in row] for row in raw]
    delta=max(sum(abs(a-b) for a,b in zip(u,v))/2 for u in W for v in W)
    q=[sum(pi[i]*W[i][j] for i in range(n)) for j in range(m)]
    # K-form tests delta Var(f) - Var(E[f|Y]) >=0
    A=[[delta*((int(i==k))*pi[i]-pi[i]*pi[k])-pi[i]*pi[k]*(
       sum(W[i][j]*W[k][j]/q[j] for j in range(m) if q[j])-1) for k in range(n)] for i in range(n)]
    for l in range(1,n+1):
        for t in combinations(range(n),l):
            assert det([[A[i][k] for k in t] for i in t])>=0;minors+=1
assert minors==1320
# Homogeneous quartics in 4 real quaternion coordinates: 35. Lower even degrees
# restricted to S^3 are raised by sum u_j^2=1. Check independence by F_p rank
# at actual rational stereographic inputs, not by fitting 35 formal coefficients.
p=10007
expo=[a for a in product(range(5),repeat=4) if sum(a)==4];assert len(expo)==comb(7,3)==35
rows=[]
for _ in range(80):
    v=[rng.randrange(-19,20) for _ in range(3)]; b=sum(a*a for a in v)
    den=pow(1+b,-1,p)
    u=[(1-b)*den%p]+[2*a*den%p for a in v]
    assert sum(a*a for a in u)%p==1
    row=[]
    for a in expo:
        v0=v1=1
        for t,k in zip(u,a):v0=v0*pow(t,k,p)%p;v1=v1*pow(-t,k,p)%p
        assert v0==v1;row.append(v0)
    rows.append(row)
rank=0
for j in range(35):
    i=next(i for i in range(rank,len(rows)) if rows[i][j]%p)
    rows[rank],rows[i]=rows[i],rows[rank]
    c=pow(rows[rank][j],-1,p);rows[rank]=[a*c%p for a in rows[rank]]
    for i in range(rank+1,len(rows)):
        s=rows[i][j];rows[i]=[(a-s*b)%p for a,b in zip(rows[i],rows[rank])]
    rank+=1
assert rank==35 and 32*rank==1120
# Fundamental center gauge flips on a 3x3 Wilson open patch with 4 square cycles.
edges=[(x+3*y,x+1+3*y) for x in range(2) for y in range(3)]
edges += [(x+3*y,x+3*(y+1)) for x in range(3) for y in range(2)]
end={tuple(sorted(e)):i for i,e in enumerate(edges)}
plaquettes=[[end[tuple(sorted((u,v)))] for u,v in zip((a,a+1,a+4,a+3),(a+1,a+4,a+3,a))]
            for a in (0,1,3,4)]
def cycles(bits):return tuple(sum((bits>>i)&1 for i in P)%2 for P in plaquettes)
coboundaries={sum((((s>>x)^(s>>y))&1)<<i for i,(x,y) in enumerate(edges)) for s in range(2**9)}
assert len(coboundaries)==2**8 and all(cycles(b)==(0,0,0,0) for b in coboundaries)
seen=set();orbits=[]
for g in range(2**12):
    if g in seen:continue
    o={g^b for b in coboundaries};seen.update(o)
    assert len(o)==2**8 and all(cycles(t)==cycles(g) for t in o)
    orbits.append(cycles(g))
assert len(set(orbits))==len(orbits)==2**(12-9+1)
# Six length-three paths between common endpoints: only their five relative signs.
classes={min(m,m^63) for m in range(64)}
assert len(classes)==32 and 18-(2+2*6)+1==5
print('PASS: 1320 exact PSD minors for posterior SDPI; rank 35 of actual even quaternion restrictions; 4096 shield sign patterns, 16 center-orbits; 32 staple lift classes, alphabet cap 1120.')

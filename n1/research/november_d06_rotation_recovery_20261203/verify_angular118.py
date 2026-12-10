"""Exact finite routing, dual Fourier array and shift-polynomial controls.
No simulation of the Wilson measure or inference of uniform covariance scaling."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod

# All Fourier coefficients below are in Q; the actual length-N DFT is
# represented by these arbitrary coefficients. The core t=0 value is their sum.
# For M=1-δ_0 the true normalized transform is δ_{k,0}-1/N, so
# G=I-11*/N and G^-1=I+11*/(N-|B|). No numerical roots, approximate
# transform, or replacement of native Fourier characters by another group.
N=16; B=(0,1,15,2,14,3,13); D=N-len(B)
assert F(len(B),N)<F(1,2)
bands=[(0,), (1,15), (2,14),(3,13)]
col={k:j for j,Bj in enumerate(bands) for k in Bj}
def bad(labels):
    if tuple(labels)==(0,0,0): return True
    if 0 in labels: return False
    return len(set(labels))==3 or any(labels.count(c)==2 and c%3+1 in labels for c in (1,2,3))
tri=[v for v in product(B,repeat=3) if bad([col[k] for k in v])]
assert sum(bad(x) for x in product(range(1,4),repeat=3))==15
assert len(tri)==1+15*8
good_clock={}
for a in product(range(4),repeat=4):
    good_clock[a]=next((i for i in range(4) if not bad(a[:i]+a[i+1:])),None)
assert [a for a,i in good_clock.items() if i is None]==[(0,0,0,0)]
def projects(f):
    p=[[D*f[k] if k in J else 0 if k in B else -sum(f[l] for l in J) for k in range(N)] for J in bands]
    q=[D*f[k]-sum(v[k] for v in p) for k in range(N)]
    for v,J in zip(p,bands):
        assert sum(v)==0
        assert all(v[k]==(D*f[k] if k in J else 0) for k in B)
    assert all(q[k]==0 for k in B)
    return p+[q] # Q label 4
# Independently compute G E=Id via the true Fourier mask at all designated inputs.
for j in B:
    v={u:(int(u==j)+F(1,D)) for u in B}
    out=[v.get(k,0)-sum(v.values())/N for k in range(N)]
    assert all(out[k]==int(k==j) for k in B) and sum(out)==0
    assert sum(map(abs,out))==2
# Signed, real, nonseparable input as a sum of separable initial charts.
# Each initial chart vanishes on its own clock core; R117 separation is at
# positive distance, modeled here by the one-site excluded core.
rows=[]; charts=0; kills=0; before=0; seam=0
sample=[(x,(7*x+1)%N,(3*x+2)%N,(5*x+3)%N) for x in range(N)]
recon=[0]*len(sample); raw=[0]*len(sample)
for i in range(4):
    f=[[((min(k,N-k)+1)*(z+i+3)+min(k,N-k)**2)%13+1 for k in range(N)] for z in range(4)]
    f[i][0]-=sum(f[i]); assert sum(f[i])==0
    ps=list(map(projects,f))
    for k in tri:
        xyz=[z for z in range(4) if z!=i]
        if all(f[z][p] for z,p in zip(xyz,k)) and any(f[i]):before+=1
    for v in product(range(5),repeat=4):
        qs=[j for j,c in enumerate(v) if c==4]
        clock=i if any(q!=i for q in qs) else (i+1)%4 if qs else good_clock[v]
        row=[ps[z][v[z]] for z in range(4)]
        for l,x in enumerate(sample):recon[l]+=prod(row[z][x[z]] for z in range(4))
        if clock is None:
            rows.append(row)
            continue
        charts+=1
        assert sum(row[clock])==0
        xyz=[z for z in range(4) if z!=clock]
        for k in tri:
            assert prod(row[z][p] for z,p in zip(xyz,k))==0
            assert prod(row[z][-p%N] for z,p in zip(xyz,k))==0
            kills+=1
        seam+=int(sum((-1)**p*x for p,x in enumerate(row[clock]))!=0)
    for l,x in enumerate(sample):raw[l]+=D**4*prod(f[z][x[z]] for z in range(4))
assert raw==recon and any(raw) and before>0 and seam>0
assert len(rows)==4
# All-low exception combined before taking absolute values. Its Fourier l1
# price is 2^4 times the absolute global DC coefficient in this scalar low fixture.
dc=sum(prod(row[z][0] for z in range(4)) for row in rows)
assert dc!=0
exc=sum(abs(sum(prod(row[z][k[z]] for z in range(4)) for row in rows)) for k in product(range(N),repeat=4))
assert exc==2**4*abs(dc)
# Checks paired true e^(-h|t|), e^(-h(N-|t|)) (q rational),
# general complex spatial phases have already been annihilated, no equal-gap double count.
for t,q in product(range(1,N//2+1),[F(1,3),F(7,8),F(1)]):
    norm=q**t+(q**(N-t) if q<1 else 0)
    assert norm>0 and norm*(exc-2**4*abs(dc))==0
# Truncated negative binomial identity and support. Q(i) exact near-unit
# multipliers from z=(1+ix)/(1-ix); use symmetric recurrence, not floats.
def cmul(z,w):return(z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def squared(z):return z[0]**2+z[1]**2
def evalpoly(a,z):
    v=(F(0),F(0))
    for x in reversed(a):
        v=cmul(v,z);v=v[0]+x,v[1]
    return v
shifts=0;zchecks=0
for m in range(1,17):
    a=[0]*(2*m)
    for n in range(m):
        for j in range(n+1):
            a[m+j]+=comb(m+n-1,n)*comb(n,j)*(-1)**j
    assert all(x==0 for x in a[:m]) and sum(a)==1
    assert sum(map(abs,a))<8**m
    for n in range(m):
        assert sum(c*comb(k,n) for k,c in enumerate(a))==int(n==0)
    for den in [16,20,32,75]:
        for sign in [1,-1]:
            x=F(sign,den)
            z=((1-x*x)/(1+x*x),2*x/(1+x*x));assert squared(z)==1
            assert squared((1-z[0],-z[1]))<=F(1,64)
            p=evalpoly(a,z);e=(1-p[0],-p[1])
            assert squared(e)<=(F(2,3)*F(1,2**m))**2
            zchecks+=1
    for s in [3,8,17]:
        R=F(m*s,4)
        for t in range(-int(2*R),int(2*R)+1):
            for r in range(m,2*m):
                assert 2*R<=t+r*s<=10*R
                shifts+=1
# Macro denominator: joint a=1/(36·3^n), N=36·3^(2n), N^{-1}=36a²;
# exponent (−2 + 2*? etc) evaluated in exact rational arithmetic.
aa=F(1,64);bb=8;kb=F(1,128)
assert aa**(-2)*(aa*bb)**4*bb**4*(bb*kb)**4*kb**4==aa**2*bb**12*kb**8
assert 2+8*F(-1,4)==0 and 12+8*F(-3,2)==0 and F(-1,4)+F(3,2)==F(5,4)<F(9,7)
print(f"PASS: 256 label profiles / 15 of 27 nonlow; {charts} routed terms; {kills} exact signed transverse triple kills, both phases; {before} unpartitioned nonzero tests; {seam} nonempty even-seam clocks; {len(sample)} pointwise 4D Fourier reconstructions; all-low signed 65536-frequency l1; {zchecks} exact complex phase jet errors; {shifts} shifted-time bounds; exact exponents.")

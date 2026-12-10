"""Actual R130 angular/true-band reprice, exact finite certificates (not continuum)."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb, factorial
from pathlib import Path
from hashlib import sha1
from random import Random

here=Path(__file__).resolve().parent
pins={
 'r118_research/twocut118.md':'088349c41de0ce0723df2b5333bb0367c78a1885',
 'r118_research/literal_tail118.md':'1d9ccb18d5b4af6cdc54680daa4935c7cf584c08',
 'r120_research/walk_review120.md':'a31903ce13dab6bb1358424e3855be3d73d40577',
 'r121_research/uniform121.md':'73493c63424eb2c05b8146061e1a181f1db03e35',
 'r123_research/gate123.md':'c53d66161dbd8bcf0feae3b930ba43552916b1ed',
 'r124_research/mask124.md':'b975373b025512b543e4e9449a160a1122cdaecc',
 'r124_research/island124.md':'da3c8eb6d2d8d32edc139ccf0e060baea2f2407c',
 'r125_research/micro125.md':'e6f39233eddcac6db26e28be5fc7347e2538f7db',
 'r125_research/strands125.md':'34f68fa3a9b420319a654ae3f399dc33623df0fe',
 'r125_research/fsum125.md':'3574ea0e2fa377bf45cc2790413b03ce811d15f9',
 'r126_research/angular126.md':'31486b2fdf7627208df895ed7d3f99df24589b9b',
 'r126_research/angular_review126.md':'f065b187330deba2e3b4e93af2dc8c7ec7eea9db',
 'r126_research/strand126.md':'fe5dcc548e258e2e7fdee27c526aa12cb5ed6765',
 'r126_research/strand_review126.md':'181ec226b1afcc4c7bd97fb7006abb72dbc461a3',
 'r126_research/clock126.md':'aad9083e3743290b66cdbf5f28c00be2fcf77dfd',
}
for path, expected in pins.items():
    p=here/Path(path).name
    if not p.is_file(): p=here.parent/path
    b=p.read_bytes()
    assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==expected, path

def expub(x,n=32):
    assert 0<=x<n+1
    return sum(x**k/factorial(k) for k in range(n))+x**n/factorial(n)/(1-x/(n+1))
def elog(x,n=100):
    z=(x-1)/(x+1); assert 0<=z<1
    low=2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    return low,low+2*z**(2*n+1)/((2*n+1)*(1-z*z))

t=F(127,1000);a=F(999,1000);q=F(99,100);d=F(43,100)
g=(1+t)*F(101,100)**2/2
assert g==F(11496527,20000000)
assert a*q-4*g*d==F(154339,500000000)>F(3,10000)
assert 8*(1+1/t)*F(104,100)**2+64==F(11174816,79375)<141
assert expub(F(188,1000))<F(1207,1000) and expub(F(1))<F(271829,100000)
assert F(301,100)*expub(F(188,1000))<F(364,100)
assert 2*F(364,100)*expub(F(1))/F(99,5)<F(9995,10000)
assert 2*F(364,100)*expub(F(1))<20
r=F(99,5);a0=141*r*r;b0=8*r;T=F(108,10**6);h=F(1,10**9)
assert (a0+2*b0)*(T+h)/16==F(150106377861,400000000000)<F(376,1000)
assert (T+h)/8<F(1,2800) and r*(T+h)+F(1,1000)<F(3,100)
J=10**7
assert F(comb(J+1,4),10**12)>(J+2)**2
assert F(13668,100000)*F(1001,1000)<F(14,100)
p=5*F(13668,100000)*F(1001,1000)
assert p==F(3420417,5000000) and expub(F(377,1000))<F(729,500)
assert p*expub(F(377,1000))<1
lo,hi=elog(F(178,25))
assert F(1695952274766,10**15)<8*T*lo<8*T*hi<F(1695952274767,10**15)
assert 8*T*lo>8*F(964,10**7)*hi

# Young inequality, true fee monotonicity and exact near geometric series margin.
for x,y in product(range(-30,31),repeat=2):
    x=F(x,7);y=F(y,11)
    assert (x+y)**2<=(1+t)*x*x+(1+1/t)*y*y
for m in [J+1+i for i in range(1000)]+[10**12,10**9,10**8]:
    assert (m+1)**3-(m-3)*(m+2)**2==2*m*m+11*m+13 > 0
    assert F(comb(m,4),10**12)>(m+1)**2
# Actual ordinary cubic NB anchor counts, as used before endpoint constraints.
# Enumerate directed walks on a covering lattice (period >16 makes these local).
vs=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
states={((0,0,0),-1):1}
counts=[1]
for n in range(1,10):
    new=Counter()
    for (x,last),m in states.items():
        for j,v in enumerate(vs):
            if last!=-1 and j==last^1: continue
            new[tuple(i+w for i,w in zip(x,v)),j]+=m
    states=new
    counts.append(sum(states.values()))
    assert counts[-1]==6*5**(n-1)
for ell in range(10):
    n=sum(counts[a]*counts[ell-a] for a in range(ell+1))
    assert n <= F(36,25)*(ell+1)*5**ell # both first-hop prefactors incl empty
# Noncommuting real SU2 links, exact repeated adjoint-square character identity.
# Genuine ordinary PW term chi_j(plaquette) lives in isotype j on each of 4
# fundamental variables (left/right inversion preserves it).
def mul(a,b):
    w,x,y,z=a;W,X,Y,Z=b
    return(w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(q):return(q[0],-q[1],-q[2],-q[3])
I=(F(1),F(0),F(0),F(0))
qs=[tuple(map(F,q)) for q in [(0,1,0,0),(0,0,1,0),(F(1,2),F(1,2),F(1,2),F(1,2)),(F(3,5),F(4,5),0,0),(F(2,3),F(-1,3),F(2,3),0)]]
for x in qs:assert sum(y*y for y in x)==1 and mul(x,inv(x))==I
assert mul(qs[2],qs[3])!=mul(qs[3],qs[2])
def face(i):
    a,b,c,d=[qs[(i+k)%5] for k in range(4)]
    return mul(mul(a,b),mul(inv(c),inv(d)))
def char(j,p):
    x=2*p[0]; a,b=F(1),x
    for k in range(2,2*j+1):a,b=b,x*b-a
    return b if j else a
def leg(n,p):
    P=I
    for _ in range(n):P=mul(P,p)
    raw=4*P[0]**2-1
    out=Counter({0:F(1)})
    out[n]+=char(n,p);out[n-1]-=char(n-1,p)
    assert raw==sum(out.values())
    return out
def group(coeff,J):
    out=Counter()
    for j,v in coeff.items():out[j if j>J else 0]+=v
    return out
N=0
for k,n,m,Jsmall,floor,Tsmall in product(range(5),range(1,6),range(1,5),range(3),[1,5],[3,9,17]):
    A=leg(n,face(k));B=leg(m,face((k+2)%5))
    GA=group(A,Jsmall);GB=group(B,Jsmall)
    def grade(j):return 4*j if 4*j>=floor else 0
    hot=sum(x*y for a,x in GA.items() for b,y in GB.items() if grade(a)+grade(b)>=Tsmall)
    cold=sum(x*y for a,x in GA.items() for b,y in GB.items() if grade(a)+grade(b)<Tsmall)
    bare=sum(x*y for a,x in A.items() for b,y in B.items() if grade(a if a>Jsmall else 0)+grade(b if b>Jsmall else 0)>=Tsmall)
    assert hot==bare and cold+hot==sum(A.values())*sum(B.values())
    N+=1

# Exact cheap orientation for two true spin arrays: Cauchy then AMGM,
# finite fixtures for the quoted leading spend calculation.
rng=Random(130)
K=0
for k in range(3000):
    aa=[rng.randrange(20) for _ in range(9)]
    bb=[rng.randrange(20) for _ in aa]
    S1=sum(x*x for x in aa);S2=sum(y*y for y in bb);C=sum(x*y for x,y in zip(aa,bb))
    S=min(S1,S2)
    assert (a0*S+b0*(S+C))**2<=(a0+2*b0)**2*S1*S2
    K+=1

print(f'PASS {len(pins)} frozen actual inputs; 3721 exact Young and 1003 branch monotonic/fee guards; 9 native NB anchor and 10 two-leg count guards; {N} exact real noncommuting SU2 square-PW hot/cold partition checks, {K} cheap true-band spend tests. New gamma within rational [0.001695952274766, 0.001695952274767].')

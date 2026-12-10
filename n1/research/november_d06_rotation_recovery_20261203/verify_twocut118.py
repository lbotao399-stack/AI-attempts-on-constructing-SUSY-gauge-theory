"""Exact R118 finite certificates; standard library only, no floating checks."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product

q,s,lam=F(37,200),F(7,50),50
directions=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
target={(1,0,0,0),(0,0,0,1)}

def returns(initial,n):
    a={initial:1}
    hits=[]
    survivors=1
    for k in range(1,n+1):
        b=defaultdict(int)
        for (x,y,z,i),v in a.items():
            for j,(dx,dy,dz) in enumerate(directions):
                if j==i^1: continue
                b[x+dx,y+dy,z+dz,j]+=v
        h=sum(b.pop(site,0) for site in target)
        assert sum(b.values())+h==5*survivors
        survivors=5*survivors-h
        hits.append(h); a=b
    return hits

h=returns((1,0,0,0),28)
h_back=returns((0,0,0,1),12)
assert h[:12]==h_back
assert h[:8]==[0,0,0,4,16,44,256,748]
front=sum(q**k*h[k-1] for k in range(1,29))
# Backward FREE suffix envelope: (P^n 1_e)(start), including intermediates on e.
a={t:1 for t in target}
for n in range(1,17):
    b=defaultdict(int)
    for (x,y,z,j),v in a.items():
        dx,dy,dz=directions[j]
        for i in range(6):
            if i^1!=j: b[x-dx,y-dy,z-dz,i]+=v
    assert sum(b.values())==2*5**n
    a=b
assert max(a.values())==141948996
suffix=F(max(a.values()),5**16)
tail=suffix*(5*q)**29/(1-5*q)
assert front < F(182,10000) and tail < F(13,10000) and 50*(front+tail)<1
assert all(h[k-1]<=5**(k-2) for k in range(4,29))
# Independent direct enumeration of the first few return words.
def brute(a,k,done):
    x,y,z,i=a
    for j,(dx,dy,dz) in enumerate(directions):
        if i^1==j:continue
        b=x+dx,y+dy,z+dz,j
        if b in target: done[k-1]+=1
        elif k<len(done):brute(b,k+1,done)
b=[0]*8;brute((1,0,0,0),1,b);assert b==h[:8]
# Use the elementary exp-series upper bound after degree n:
# successive ratios after degree n+1 are at most x/(n+2).
def exp_upper(x,n):
    e=t=F(1)
    for k in range(1,n+1):t=t*x/k;e+=t
    return e+(t*x/(n+1))/(1-x/(n+2))
a,b0,r,c=F(27,100),F(39,10),F(3,5),F(67,10)
assert exp_upper(a,8)<q/s and exp_upper(b0,18)<lam
# Full-K thermal log-norm constant and domain.
assert r/b0==F(2,13)
assert 4*F(16,100)/F(95,100) < F(7,10)
assert 2+F(1,2)*F(53,100)*(4/F(95,100))**2 < c
assert c*r/(4*a*b0) < F(96,100)
assert 8*r-1>3 # beta=4 log N, raw tail squared
# Rational multi-leg test of the combined R_D^2 Abel price:
# signed exponents are 2*sigma, |sigma|<=1.
def p(j,x):return 4*j*x+2*x*x+3*x
n_abel=0
for j,d,D,pow2 in product([F(i,2) for i in range(15)],range(6),range(9),[-2,-1,0,1,2]):
    assert 2*p(j+d,D)+abs(pow2)*p(j,d)<=2*p(j,D+d)
    n_abel+=1
# Lattice-valued finite anchored paths and joint selective cutoff: compare
# actual max/degree-square with relative row budgets; lengths in lattice units.
samples=[[(0,1,2,3)*k for k in (1,3)],[(0,1,2,3,4,5)*k for k in (1,5)],
         [tuple(range(5))+ (0,1,2,3)*k for k in (2,6)]]
from collections import Counter
n_weight=0
for paths in product(*samples):
    d=Counter(); M=0; l=0
    for w in paths:
        uses=Counter(w);d.update(uses);M+=max(uses.values());l+=len(w)
    S=a*l+b0*M
    for beta in [F(80),F(120),F(160),F(400)]:
        if S<=r*beta:
            assert c*sum(v*v for v in d.values())/beta<=F(96,100)*S
            n_weight+=1
print("R118 full electric selective pricing: exact 28-step killed NB counts, direct first 8,")
print("first-return prefix =",front,"tail bound =",tail,"; 50*(prefix+tail)<1")
print(n_abel,"joint Abel exponents;",n_weight,"finite kept multi-leg prices; exact calendar/revisit thresholds OK")

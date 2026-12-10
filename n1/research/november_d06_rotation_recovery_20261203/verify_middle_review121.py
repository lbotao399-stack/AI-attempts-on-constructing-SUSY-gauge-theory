"""Independent exact fixtures: Haar PW on S^3, oriented plaquettes and local flux.
No third-party numerical integration. These do not test the infinite Wilson estimates.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
from random import Random

def ch(n):
    a,b=[1],[0,2]
    for _ in range(n):
        a,b=b,[v-w for v,w in zip([0]+[2*x for x in b],a+[0]*(len(b)+1-len(a)))]
    return a

def ev(p,x):
    res=0
    for v in reversed(p): res=res*x+v
    return res

@lru_cache(None)
def moment(a,b):
    if a%2 or b%2: return Q(0)
    i,j=a//2,b//2
    return Q(factorial(2*i)*factorial(2*j),4**(i+j)*factorial(i)*factorial(j)*factorial(i+j+1))

@lru_cache(None)
def pair(a,b,c,s):
    # mean x0^a (c*x0+s*x1)^b with x uniform on unit S^3
    return sum(comb(b,k)*c**(b-k)*s**k*moment(a+b-k,k) for k in range(0,b+1,2))

def prodmean(p,q,c,s):
    return sum(ai*bj*pair(i,j,c,s) for i,ai in enumerate(p) if ai for j,bj in enumerate(q) if bj)

def qmul(q,p):
    a,b,c,d=q; e,f,g,h=p
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q): return (q[0],-q[1],-q[2],-q[3])
def fold(xs):
    q=(1,0,0,0)
    for x in xs: q=qmul(q,x)
    return q

conv=loops=haar=0
for c,s in [(Q(3,5),Q(4,5)),(Q(-5,13),Q(12,13)),(Q(0),Q(1))]:
    # Full central projection on arbitrary (nonclass at U=1) translated character.
    for j,k in product(range(8),repeat=2):
        assert (2*j+1)*prodmean(ch(2*j),ch(2*k),c,s)==(ev(ch(2*k),c) if j==k else 0)
        conv+=1
    # Actual repeated elementary square has the claimed central zero-spin subsource
    # and high-irrep signs; include the exceptional d=1 (zero instead of one).
    for d in range(1,13):
        pp=ch(2*d); pp[0]+=1
        for i,z in enumerate(ch(2*d-2)): pp[i]-=z
        for j in range(14):
            got=(2*j+1)*prodmean(ch(2*j),pp,c,s)
            want=((j==0)+(j==d)-(j==d-1))*ev(ch(2*j),c)
            assert got==want
            haar+=1

qs=[(Q(3,5),Q(4,5),0,0),(Q(-5,13),0,Q(12,13),0),
    (Q(8,17),0,0,Q(15,17)),(Q(1,2),Q(1,2),Q(1,2),Q(1,2))]
path=[qs[0],qs[1],inv(qs[2]),inv(qs[3])]
for w in [path[i:]+path[:i] for i in range(4)]+[list(map(inv,reversed(path)))]:
    P=fold(w)
    for d in range(1,18):
        Pd=fold(w*d); tr=4*Pd[0]**2-1
        assert tr==1+ev(ch(2*d),P[0])-ev(ch(2*d-2),P[0]); loops+=1

orders=0
for n in range(9):
    counts=Counter(tuple(t.count(e) for e in range(3)) for t in product(range(3),repeat=n))
    for hh,m in counts.items():
        assert m*prod(factorial(h) for h in hh)==factorial(n)
        assert 0**hh[0]==(hh[0]==0) # zero-bandwidth link contributes exactly no marked word
        orders+=1
for h in range(161):
    assert factorial(h//2)**2<=factorial(h)

N=8
D=[tuple((sgn if k==ax else 0) for k in range(3)) for ax in range(3) for sgn in [1,-1]]
def step(x,d): return tuple((u+v)%N for u,v in zip(x,d))
def adj(x): return {step(x,d) for d in D}
def E(x,y): return tuple(sorted((x,y)))
def fronts(a,b):
    U={E(a,u) for u in adj(a)-{b}}; V={E(b,v) for v in adj(b)-{a}}
    ws=[E(u,w) for u in adj(a)-{b} for w in adj(u)-{a}]
    assert len(ws)==len(set(ws))==25
    W=set(ws); assert len((U|V|W|{E(a,b)}))==36
    return U,V,W
graph=0
rng=Random(20261210)
for sample in range(150):
    flux=Counter(); charge=Counter()
    for it in range(3):
        x=(0,0,0); charge[x]+=1
        for _ in range(35+sample%6):
            y=step(x,rng.choice(D)); flux[E(x,y)]+=1 if x<y else -1; x=y
        charge[x]+=1
    J={e:abs(v) for e,v in flux.items()}
    for e,j in J.items():
        if not j: continue
        a,b=e; U,V,W=fronts(a,b)
        su,sv,sw=(sum(J.get(f,0) for f in F) for F in (U,V,W))
        qw=sum(charge[u] for u in adj(a)-{b})
        assert j<=su+charge[a] and j<=sv+charge[b] and su<=sw+qw
        assert j+su+sv+sw >= 4*j-2*charge[a]-charge[b]-qw
        graph+=1
print(f'PASS exact translated SU(2) PW {conv}; repeated plaquette projections {haar}; oriented quaternion words {loops}; marked allocations {orders}; even/odd factorial {161}; locally charged spin-flow frontiers {graph}.')

# Optional generation of independent all-index certificates (no editing others' sources):
# python3 -I -B verify_middle_review121.py /tmp/MiddleReview121.lean
import sys
if len(sys.argv)>1:
    from pathlib import Path
    Path(sys.argv[1]).write_text(r'''import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace D06R121MiddleAudit

def traceLaurent (d k : ℕ) : ℤ := (if k=0 then 1 else 0) + (if k=d then 1 else 0)

/-- SU(2) character multiplicity is the difference of adjacent symmetric
Laurent coefficients; here 1+z^d+z^(-d) with d>0. Includes the d=1 cancellation. -/
theorem multiplicity (d k : ℕ) (_hd : 0<d) :
    traceLaurent d k - traceLaurent d (k+1) =
    (if k=0 then 1 else 0) + (if k=d then 1 else 0) -
    (if k+1=d then 1 else 0) := by
  simp [traceLaurent]

theorem paid_label_sums (a b d : ℕ) (ha : a≤d) (hb : b≤d) :
    (a+1)^2 * (b+1)^2 ≤ (d+1)^4 := by
  calc
    _ ≤ (d+1)^2 * (d+1)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
      (Nat.pow_le_pow_left (by omega) 2)
    _ = _ := by ring

theorem zero_left_spend (a b : ℕ) (ha : a=0) : a*(1+a+b)=0 := by simp [ha]
#print axioms multiplicity
#print axioms paid_label_sums
#print axioms zero_left_spend
end D06R121MiddleAudit
''')

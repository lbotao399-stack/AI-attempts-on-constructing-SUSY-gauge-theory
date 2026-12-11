"""Finite exact checks for low_horizontal144.md; not Wilson continuum data."""
from fractions import Fraction as Q
from hashlib import sha1
from pathlib import Path
from random import Random

def blob(b): return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
HERE=Path(__file__).resolve().parent
candidates=(HERE, HERE.parent/'r143_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203',
            HERE.parent/'r144_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203')
pins={
 "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
 "shell138.md":"6bf754a651082b9ff57b44d850b4f1259549b767",
 "hodge141.md":"eea11f616385cf6e5717621754a39960232c3547",
 "hodge_static142.md":"8c3c379bef44cd5e3f5e801d45583a260f5b7e80",
 "gauss_ward143.md":"02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4",
}
for name,expected in pins.items():
    p=next((x/name for x in candidates if (x/name).is_file()),None)
    assert p is not None, name
    assert blob(p.read_bytes())==expected,(name,blob(p.read_bytes()))
print("actual source pins:",len(pins))

rng=Random(144)
count=0
# Different weights and signed coordinate gradients. The normalized probability
# derivative of sqrt(w) contains a sqrt; its square and cutoff product are rational.
for n in range(1,9):
    for d in range(1,6):
        for _ in range(20):
            r=[rng.randrange(1,20) for _ in range(n)]
            w=[Q(i,sum(r)) for i in r]
            g=[[Q(rng.randrange(-20,21),rng.randrange(1,10)) for _ in range(d)] for _ in r]
            m=[sum(w[i]*g[i][j] for i in range(n)) for j in range(d)]
            var=sum(w[i]*sum((g[i][j]-m[j])**2 for j in range(d)) for i in range(n))
            assert var==sum(w[i]*sum(t*t for t in g[i]) for i in range(n))-sum(t*t for t in m)
            L=Q(rng.randrange(1,20),3)
            c=Q(rng.randrange(0,9),8)
            dc=[Q(rng.randrange(-8,9),7) for _ in range(d)]
            dg=[[-L*(g[i][j]-m[j])/2 for j in range(d)] for i in range(n)]
            assert all(sum(w[i]*dg[i][j] for i in range(n))==0 for j in range(d))
            cutoff=sum(w[i]*sum((dc[j]+c*dg[i][j])**2 for j in range(d)) for i in range(n))
            assert cutoff==sum(t*t for t in dc)+c*c*L*L*var/4
            assert var<=max(sum(t*t for t in x) for x in g)
            count+=1
print("softmin derivative/metric identities:",count)

# Finite path inequality (two one-coordinate segments with arbitrary real amplitudes)
count=0
for _ in range(800):
    x,y,z=[Q(rng.randrange(-30,31),rng.randrange(1,9)) for _ in range(3)]
    assert x*x<=2*z*z+4*((x-y)**2+(y-z)**2)
    count+=1
print("two-segment scalar energy guards:",count)

def mm(a,b):
    assert len(a[0])==len(b)
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a):return [list(r) for r in zip(*a)]
def make(n,m): return [[Q(rng.randrange(-9,10),rng.randrange(1,6)) for _ in range(m)] for _ in range(n)]
# Non-square rational isometry: map low Hilbert dimension 2 into horizontal
# subspace of dimension 3. W chosen with actual nontrivial orthonormal columns.
W=[[Q(3,5),Q(0)],[Q(4,5),Q(0)],[Q(0),Q(1)],[Q(0),Q(0)]]
Wt=tr(W)
assert mm(Wt,W)==[[Q(1),Q(0)],[Q(0),Q(1)]]
assert all(x==0 for x in W[-1]) # vertical test e4
count=0
for _ in range(60):
    h,k,u,v=make(2,2),make(2,2),make(2,1),make(1,2)
    H=mm(mm(W,h),Wt); K=mm(mm(W,k),Wt)
    assert mm(H,K)==mm(mm(W,mm(h,k)),Wt)
    assert mm(mm(mm(v,Wt),H),mm(W,u))==mm(mm(v,h),u)
    assert mm(mm(mm(mm(v,Wt),H),K),mm(W,u))==mm(mm(mm(v,h),k),u)
    count+=1
print("ordered low-coordinate matrix checks:",count)

# On both calendars ignore only beta-polynomials when balancing a-powers;
# x=ell^-2, ell=sqrt inverse x, lambda/A=x³, low norm error squared ~x².
for n in range(2,100):
    x=Q(1,n*n)
    assert x**3/x + x*x == 2*x*x
for lam in (Q(1,2),Q(1)):
    ell=lam/6
    assert lam/2-ell==2*ell==lam/3
print("spectral localization balance: 98 exact fixtures + both physical calendars")
print("finite algebra only; actual analytic proof and independent review are separate")

"""R142 independent native Dot referee. All computations are exact rational/integer.
In a native replay directory this reads sibling true source blobs. No network.
These fixtures test measures/calendars/algebra, not the interacting Wilson law.
"""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCOPE = Path("n1/research/november_d06_rotation_recovery_20261203")
PINS = {
    "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
    "collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
    "capped_source_trace135.md":"754a39db6bee776b6476764634c341c3329efa33",
    "good_domain141.md":"bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0",
    "good_review141.md":"6d73c0da2e392b5015241bb78a0f1bc83ab5fb9d",
    "near_angular_window.md":"42dd68ec970da91dcce4d638c9515416465b43cd",
    "hodge140.md":"14ef665f9fa9043de0063f0fdf6adea6184abf99",
    "hodge139.md":"7951a9720f66e1c92a2437038609ba90fe35262b",
}
for name, expected in PINS.items():
    candidates = [HERE/name, HERE.parent/"r141_leads"/"replay_repo"/SCOPE/name,
                  HERE.parent/"r140_leads"/"replay_repo"/SCOPE/name]
    p = next(p for p in candidates if p.is_file())
    data = p.read_bytes()
    assert sha1(b"blob "+str(len(data)).encode()+bytes([0])+data).hexdigest() == expected, name

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def apply(A,f): return [dot(a,f) for a in A]
def power(A,n):
    B = [[Q(i==j) for j in range(len(A))] for i in range(len(A))]
    for _ in range(n): B = [[dot(row,col) for col in zip(*A)] for row in B]
    return B
def pairing(mu,f,A,g): return dot([p*x for p,x in zip(mu,f)],apply(A,g))
def center(mu,f): return [v-dot(mu,f) for v in f]
def mass(mu,K): return sum(p*sum(row) for p,row in zip(mu,K))
# Reversible 4-state path chain, nonuniform equilibrium, distinct initial bad sheets.
ps=[Q(x,20) for x in [7,5,6,2]]
flows=[[Q(0) for _ in ps] for _ in ps]
for i,j,z in [(0,1,3),(1,2,2),(0,2,2),(2,3,2),(0,3,1)]:
    flows[i][j]=flows[j][i]=Q(z,100)
K=[[flows[i][j]/ps[i] for j in range(4)] for i in range(4)]
for i in range(4): K[i][i]=1-sum(K[i])
assert all(x>=0 for row in K for x in row)
O=[0,1,2]; r=ps[3]; gm=[ps[i]/(1-r) for i in O]
D=[[K[i][j] for j in O] for i in O]
R=[row[:] for row in D]
for i in O: R[i][i]+=1-sum(D[i])
# D^n is killed at any exit even if a return occurs before n.
nchecks=tailchecks=0
for t in range(9):
    Kt,Dt,Rt=power(K,t),power(D,t),power(R,t)
    T=[[Rt[i][j]-Dt[i][j] for j in O] for i in O]
    ext=lambda i,j: Kt[i][j]-(Dt[i][j] if i in O and j in O else 0)
    J=[[ps[i]*ext(i,j) for j in range(4)] for i in range(4)]
    b=sum(map(sum,J))
    assert all(x>=0 for row in J for x in row) and all(x>=0 for row in T for x in row)
    assert (b-r)/(1-r)==mass(gm,T) and b==1-(1-r)*mass(gm,Dt)
    for i in O:
        assert sum(T[i])<=1 and all(gm[i]*T[i][j]==gm[j]*T[j][i] for j in O)
    for i in range(4):
        assert sum(J[i])==sum(row[i] for row in J)<=ps[i]
    for raw in product([-3,1,4],repeat=4):
        g=center(ps,raw); w=g[:3]; w1=center(gm,w)
        lost=sum(J[i][j]*g[i]*g[j] for i,j in product(range(4),repeat=2))
        stay=pairing(gm,w,Dt,w)
        assert pairing(ps,g,Kt,g)==(1-r)*stay+lost
        assert pairing(gm,w1,Rt,w1)==pairing(gm,w,Rt,w)-dot(gm,w)**2
        assert abs(pairing(gm,w,T,w))<=dot([gm[i]*sum(T[i]) for i in O],[x*x for x in w])
        assert (1-r)*dot(gm,w)==-r*g[3]
        assert abs(lost)<=sum(sum(row)*x*x for row,x in zip(J,g))
        nchecks+=1
        for L in (Q(1),Q(5,2),Q(4)):
            for sig,rho,obs in [([sum(row) for row in J],ps,g),
                                 ([gm[i]*sum(T[i]) for i in O],gm,w)]:
                upper=L*L*sum(sig)+max(x*x for x in obs)*sum(p for p,x in zip(rho,obs) if abs(x)>L)
                assert dot(sig,[x*x for x in obs])<=upper
                tailchecks+=1

# Exact normalized quadrature DFT on a Z4^2 torus, no floating complex arithmetic.
# Model a random translate of a deterministic observable and a reversible stationary
# clock convolution. Mark values are not actual Wilson samples.
G=list(product(range(4),repeat=2)); V=len(G)
def plus(x,y): return tuple((a+b)%4 for a,b in zip(x,y))
def minus(x,y): return tuple((a-b)%4 for a,b in zip(x,y))
un={x:(17*x[0]+29*x[1]+x[0]*x[1])%9-4 for x in G}
avg=Q(sum(un.values()),V); ff={x:y-avg for x,y in un.items()}
ph=[(1,0),(0,1),(-1,0),(0,-1)]
def char(k,x): return ph[dot(k,x)%4]
def four(vec,k): return tuple(sum(vec[x]*char(k,x)[i] for x in G) for i in (0,1))
def conv(a,b): return {x:sum(a[y]*b[minus(x,y)] for y in G) for x in G}
k0={x:Q(x==(0,0)) for x in G}; step=k0.copy()
step[(0,0)]=Q(3,4)
for x in [(0,1),(0,3),(1,0),(3,0)]: step[x]=Q(1,16)
dftchecks=0
for t in range(5):
    Cf={h:sum(ff[x]*k0[y]*ff[plus(plus(x,y),h)] for x,y in product(G,repeat=2))/V for h in G}
    filt={x:un[x]**2-3*un[minus((0,0),x)] for x in G}   # asymmetric real tests OK
    sq=0
    for k in G:
        fr,fi=four(ff,k); kr,ki=four(k0,k); assert not ki
        cr,ci=four(Cf,k); assert not ci and cr==Q(1,V)*kr*(fr*fr+fi*fi)
        hr,hi=four(filt,k); sq+=cr*hr/V # pairing is real and Cf is even
        dftchecks+=1
    assert sq==sum(Cf[x]*filt[x] for x in G)
    k0=conv(k0,step)

# Exact exponential-polynomial Laplace/Gamma coefficients. Check via derivative
# of the tail polynomial times exp(-a t), and integral recursion.
gammachecks=0
for j,l,u in product(range(1,12),map(Q,[1,3,7]),[Q(0),Q(1,3),Q(9)]):
    a=l+u
    coef=[a**i/factorial(i) for i in range(j)]
    assert all(a*coef[i]-(i+1)*coef[i+1]==0 for i in range(j-1))
    assert a*coef[-1]==a**j/factorial(j-1)
    integ=1/a
    for i in range(1,j): integ=i*integ/a
    assert integ*l**j/factorial(j-1)==(l/(l+u))**j
    gammachecks+=1
# t≤N², R142 and R141 exponents, refined joint calendar; tilted profile price valid
# since theta*||h||_inf*beta = O((log N)^(3/2) N^-2) uniformly B>=1.
for aprice,new,old,horizon in [(2,-16,-12,18),(1,-17,-13,19)]:
    assert aprice+4-24+2==new
    # old refers to a normalized Fourier real-clock probe only, multiplied by V.
    assert new+4==old and aprice+4-24+horizon==0
    for n in [4,8,16,32]:
        delta=Q(1,n); Texp=horizon-delta/2
        assert aprice+4-24+Texp==-delta/2
        assert Texp+(-horizon+delta)==delta/2
# Exact rational enclosures for real exponentials on |x|≤1 (Taylor absolute tail).
def expbox(x, n=14):
    assert abs(x)<=1
    t=sum(x**i/factorial(i) for i in range(n+1))
    rem=2*abs(x)**(n+1)/factorial(n+1)
    return t-rem,t+rem
drivetests=0
for seed,eps in product(range(11),[Q(1,31),Q(1,113),Q(-1,103)]):
    g=center(ps,[Q((13*i+17*seed)%19-9,3) for i in range(4)])
    L=Q(2); sig2=dot(ps,[x*x for x in g]); ds=[eps**2*(Q((5*i+seed)%7,2)-1) for i in range(4)]
    assert all(abs(d)<=L*eps**2 for d in ds)
    boxes=[expbox(eps*x+d) for x,d in zip(g,ds)]
    lo,hi=zip(*boxes); zl,zh=dot(ps,lo),dot(ps,hi)
    zgl,zgh=dot(gm,lo[:3]),dot(gm,hi[:3])
    assert zl>0 and zgl>0
    for i in range(4):
        E=max(abs(lo[i]/zh-1-eps*g[i]),abs(hi[i]/zl-1-eps*g[i]))
        assert E <= 5*eps**2*(g[i]**2+sig2+L)
        if i<3: # local normalizer exactly cancels the global tilt denominator
            a,b=lo[i]/zh,hi[i]/zl
            gl,gh=zgl/zh,zgh/zl
            assert a/gh <= lo[i]/zgh <= hi[i]/zgl <= b/gl
        drivetests+=1
print(f"PASS {len(PINS)} pinned sources, {nchecks} signed rare-kernel/centering fixtures, "
      f"{tailchecks} dominated truncations, {dftchecks} normalized DFT mode tests, "
      f"{gammachecks} exact Gamma filters, {drivetests} enclosed true-tilt entries; fixed/joint clock horizons 18/19.")

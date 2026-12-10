"""Independent finite exact checks of midpoint phase-reweighting lane.
They check source pins, actual torus incidence, noncommutative quaternion
linearity, degree/parity algebra, finite momentum/roster accounting.
They are not a proof by simulation of the analytic Wilson bridge bounds.
"""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product, permutations
from math import isqrt
from pathlib import Path
from random import Random

here=Path(__file__).resolve().parent
pins=[
 ('lift_mgf_candidate.md','r107_research','e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4'),
 ('dense_bridge129.md','r129_research','34d939677164e4aa575f9c008763cc22d6a5e2ad'),
 ('dense_annulus129.md','r129_research','7c0ccf958c34e7de3eb66174c03c8835722dbfbc'),
 ('screw128.md','r128_research','fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c'),
 ('screw_density128.md','r128_research','cfd2e8ce1e784267a3c4863f756fe414720a9cb5'),
 ('dense_orbit130.md','r130_research','2387c8c7e780e60bf45b1422bd8e43468b46aecf'),
]
for name, folder, pin in pins:
    path=next(p for p in (here/name,here.parent/folder/name) if p.is_file())
    b=path.read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin,name

rng=Random(132241)
def add(x, i, N, d=1):
    y=list(x); y[i]=(y[i]+d)%N; return tuple(y)
def shift(x,d,N):
    return tuple((a+b)%N for a,b in zip(x,d))
def mul(a,b):
    w,x,y,z=a; v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def conj(a):
    return a[0],-a[1],-a[2],-a[3]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
basis=[tuple(Q(i==j) for j in range(4)) for i in range(4)]
units=basis+[tuple(-u for u in p) for p in basis]+[
 (Q(1,2),Q(1,2),Q(1,2),Q(1,2)), (Q(3,5),Q(4,5),Q(0),Q(0)),
 (Q(0),Q(-3,5),Q(0),Q(4,5))]
assert all(dot(q,q)==1 for q in units)
def face_edges(x,s,t,N):
    return ((x,s),(add(x,s,N),t),(add(x,t,N),s),(x,t))
def trace(u,x,s,t,N):
    a,b,c,d=(u[e] for e in face_edges(x,s,t,N))
    return mul(mul(mul(a,b),conj(c)),conj(d))[0]
incidence=lin=shifts=gauge=0
for N in (4,6):
  X=list(product(range(N),repeat=3)); V=N**3
  E=[(x,i) for x in X for i in range(3)]; U={e:rng.choice(units) for e in E}
  h={x:rng.choice(units) for x in X}
  UH={(x,i):mul(mul(h[x],U[(x,i)]),conj(h[add(x,i,N)])) for x,i in E}
  for tau,s,t in permutations(range(3)):
    selected={(x,s) for x in X if x[t]%2==0}
    assert len(selected)==V//2
    roster={e:[] for e in selected}
    for x in X:
        es=face_edges(x,s,t,N)
        fresh=set(es)&selected
        assert len(fresh)==1
        roster[next(iter(fresh))].append(x)
        assert trace(UH,x,s,t,N)==trace(U,x,s,t,N)
        gauge+=1
    assert all(len(ps)==2 for ps in roster.values())
    assert len({p for ps in roster.values() for p in ps})==V
    for (x,i),ps in roster.items():
        assert set(ps)=={x,add(x,t,N,-1)}
        assert ps[0][tau]%2==ps[1][tau]%2
        incidence+=1
    def marked(u):
        return sum((-1)**x[tau]*trace(u,x,s,t,N) for x in X)
    m0=marked(U)
    assert marked(UH)==m0
    for i in range(3):
        for length in (1,N-1):
            d=tuple(length if j==i else 0 for j in range(3))
            UU={(x,j):U[(shift(x,d,N),j)] for x,j in E}
            assert marked(UU)==(-1)**d[tau]*m0
            shifts+=1
    for e,ps in list(roster.items())[::max(1,len(roster)//12)]:
        old=U[e]
        def fs(q):
            U[e]=q
            return sum(trace(U,x,s,t,N) for x in ps)
        coeff=tuple(fs(q) for q in basis)
        amp2=dot(coeff,coeff)
        assert amp2<=4
        for q in units:
            val=fs(q)
            assert val==dot(coeff,q)
            if amp2<1:
                assert val<1 and any(1-trace(U,x,s,t,N)>Q(1,2) for x in ps)
            lin+=1
        U[e]=old

# Scaled Fejer polynomial π/4 times the Fejer average of sign(cos θ).
# Its rational expansion has only odd Chebyshev harmonics and powers.
def chebyshev(n):
    a=[Q(1)]
    if n==0:return a
    b=[Q(0),Q(1)]
    for _ in range(1,n):
        nxt=[Q(0)]+[2*t for t in b]
        for i,t in enumerate(a):nxt[i]-=t
        a,b=b,nxt
    return b
for m in range(1,81):
    C=[Q(0)]*(m+1)
    # F_m convention has n<=m, coefficient 1-n/(m+1).
    for n in range(1,m+1,2):
        c=Q((-1)**((n-1)//2),n)*Q(m+1-n,m+1)
        for j,t in enumerate(chebyshev(n)):C[j]+=c*t
    assert all(C[j]==0 for j in range(0,m+1,2))
    assert C[m if m%2 else m-1]!=0
    for x in (Q(1,7),Q(1,2),Q(8,9),Q(1)):
        val=lambda z:sum(c*z**j for j,c in enumerate(C))
        assert val(-x)==-val(x)

# SU(2) tensor-product support: U_n (the character) obeys exact recurrence
# χ_1 χ_n=χ_(n+1)+χ_(n-1), hence each fundamental factor changes n by ±1.
for x in (Q(-1),Q(0),Q(1,7),Q(1,2),Q(8,9),Q(1)):
    u=[Q(1),2*x]
    for n in range(1,100):u.append(2*x*u[-1]-u[-2])
    assert 2*x*u[0]==u[1]
    for n in range(1,100):assert 2*x*u[n]==u[n-1]+u[n+1]

# R129 close-pair property survives any small support change. Check exact
# worst-case cardinality and ℓ1 electric degree bounds on true rosters.
gates=0
for N in (4,6,8):
    X=list(product(range(N),repeat=3)); E=[(x,i) for x in X for i in range(3)]
    V=N**3
    n={e:rng.randrange(64) for e in E}
    for a in (1,2,7):
        changed=rng.sample(E,4*a)
        n2=dict(n)
        for e in changed:n2[e]+=1
        assert sum(abs(n[e]-n2[e]) for e in E)<=4*a
        for i in range(3):
            for d in X[1::max(1,V//18)]:
                pairs=lambda s,b:sum(abs(s[(x,i)]-s[(shift(x,d,N),i)])<=b for x in X)
                for b in (0,2,4):assert abs(pairs(n, b)-pairs(n2,b))<=8*a
                assert abs(sum(n[(x,i)]>32 for x in X)-sum(n2[(x,i)]>32 for x in X))<=4*a
                gates+=1

# Momentum transfer on any AP parity sector: U A = -A U for a length-even
# signed cycle, so multiplying by A exchanges labels k -> k+π and commutes
# with fermion parity. No assumption about the internal quantum multiplicity.
for N in (4,6,8,16):
    for parity in (-1,1):
      for j in range(N):
        wrap=parity if j==N-1 else 1
        target=(j+1)%N
        assert (-1)**j*wrap==-(-1)**target*wrap
        assert (-1)**N==1

# Exact weighted-filter and shifted law TV on a four-even-sector fixture,
# with three internal fibers per label. A^2 weight is independent of k
# within an orbit; the inequality even holds for arbitrary weight arrays.
prob=0
for rep in range(128):
    p0={(k,j):Q(rng.randrange(1,100)) for k in range(4) for j in range(3)}
    z=sum(p0.values()); p0={a:v/z for a,v in p0.items()}
    filt={j:Q(rng.randrange(1,101),100)**2 for j in range(3)}
    q={k:sum(p0[k,j]*filt[j] for j in range(3)) for k in range(4)}
    p={k:sum(p0[k,j] for j in range(3)) for k in range(4)}
    w=sum(q.values()); new={k:q[(k-2)%4]/w for k in range(4)}
    assert Q(1,2)*sum(abs(new[k]-p[(k-2)%4]) for k in range(4))<=1-w
    for m in (1,2,3,7):
        D=[Q(0),Q(1),Q(2)**m,Q(1)]
        avg=sum((p[k]+new[k])/2*D[k] for k in range(4))
        assert avg>=1-Q(2)**(m-1)*(1-w)
        prob+=1

# Physical scales, exact on fourth powers of even integer bases. Also
# floor(N^(9/4)) is computable by integer fourth-root identity.
for b in (2,4,6,8,10,16):
    N=b**4; V=N**3; delta=Q(1,b); gap=Q(1,b**7); M=isqrt(isqrt(N**9))
    assert M==b**9 and gap==delta/b**6
    assert 1/(M*gap)==Q(1,b**2)
    assert Q(4*M,V)==Q(4,b**3)
print("PASS: 6 source pins;",incidence,"actual selected edge incidence checks;",lin,"noncommuting rational quaternion linearity checks;",gauge,"gauge-covariance traces;",shifts,"translation anti-character checks;",gates,"roster perturbation guards;",prob,"TV and antipodal-moment inequalities; 80 exact Chebyshev-Fejer expansions and SU(2) degree recurrence")

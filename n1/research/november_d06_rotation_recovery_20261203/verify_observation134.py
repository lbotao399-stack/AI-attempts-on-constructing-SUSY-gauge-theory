"""Finite exact checks for the R134 gauge-orbit log expansion.
Not a proof of its analytic cluster convergence, entropy, or rotation limit.
"""
from hashlib import sha1
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations,product
from random import Random
from math import factorial
here=Path(__file__).resolve().parent
pins={
    "center_quotient_covariant_transport.md":("d06_r84","cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9"),
    "actual_noise_localization.md":("d06_r85","5bfded6d3b6d93a0eddba199b4398323e53ac015"),
    "sparse_orbit_localization.md":("d06_r86","b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a"),
    "actual_scalar_source_entropy.md":("d06_r87","ef917c7b875f30f4472b435d31505faea48424c1"),
    "lift_score129.md":("r129_research","ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671"),
    "observation_hessian133.md":("r133_research","3d25529a605e121e014d93266f109938d5c48ca5"),
    "compressed_gibbs_heatbath.md":("d06_r78","69cec95f49d52927e6a12e564e7cd27e2de68d43")
}
for name,(folder,pin) in pins.items():
    cand=(here/name,here.parent/folder/name,
          here.parent/"r133_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203"/name)
    p=next(x for x in cand if x.is_file())
    b=p.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin,name

# Kruskal sign Boolean-interval partition in every connected spanning graph
# up to five indexed vertices (all 2^10 possible incompatibility graphs).
def mst(n,edges):
    par=list(range(n)); out=[]
    def root(a):
        while par[a]!=a:a=par[a]
        return a
    for e in edges:
        u,v=e
        a,b=root(u),root(v)
        if a!=b:par[b]=a; out.append(e)
    return tuple(out) if len(out)==n-1 else None
def path_edges(n,T,u,v):
    stack=[(u,[],None)]
    while stack:
        x,p,prev=stack.pop()
        if x==v:return p
        for e in T:
            if x in e:
                y=e[1] if x==e[0] else e[0]
                if y!=prev:stack.append((y,p+[e],x))
    raise AssertionError("tree path")
def subsets(xs):
    for mask in range(1<<len(xs)):
        yield tuple(x for j,x in enumerate(xs) if mask>>j&1)
n_graph=n_intervals=n_subgraphs=0
for n in range(1,6):
    all_e=tuple(combinations(range(n),2))
    for H in subsets(all_e):
        if mst(n,H) is None:continue
        buckets={}
        signs=0
        for A in subsets(H):
            T=mst(n,A)
            if T is None:continue
            buckets.setdefault(T,set()).add(A)
            signs+=(-1)**len(A)
            n_subgraphs+=1
        nonempty=0
        for T,got in buckets.items():
            extra=tuple(e for e in H if e not in T and all(f<e for f in path_edges(n,T,*e)))
            expected={tuple(sorted(set(T)|set(E))) for E in subsets(extra)}
            assert got==expected
            signed=sum((-1)**len(A) for A in got)
            assert signed==((-1)**(n-1) if not extra else 0)
            nonempty+=not extra;n_intervals+=1
        assert signs==(-1)**(n-1)*nonempty
        assert abs(signs)<=len(buckets)
        n_graph+=1

# Formal gas-vs-Mayer finite coefficients through six for three polymers,
# including repeated indexed occurrences incompatible with themselves.
weights=[Q(1,48),Q(-1,56),Q(1,75)]
incompat=lambda i,j:i==j or abs(i-j)==1
K=6
def conv(a,b):
    out=[Q(0)]*(K+1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            if i+j<=K:out[i+j]+=v*w
    return out
Z=[Q(0)]*(K+1);Z[0]=1
for C in subsets(tuple(range(3))):
    if C and all(not incompat(i,j) for i,j in combinations(C,2)):
        prod=Q(1)
        for i in C:prod*=weights[i]
        Z[len(C)]+=prod
X=Z[:];X[0]=0
logZ=[Q(0)]*(K+1);powX=[Q(1)]+[Q(0)]*K
for k in range(1,K+1):
    powX=conv(powX,X)
    for i in range(K+1):logZ[i]+=Q((-1)**(k+1),k)*powX[i]
# Compute connected graph sign sum for each list via formal partition
# recursion over subsets: total graph alternating sum is 0 if any pair
# allowed, 1 otherwise. Distinguish component of first index.
def phi(idx):
    n=len(idx);mem={0:Q(0)}
    tot=lambda mask: int(not any(incompat(idx[i],idx[j]) for i,j in combinations([k for k in range(n) if mask>>k&1],2)))
    def f(mask):
        if mask in mem:return mem[mask]
        low=mask&-mask;r=mask^low;s=r;ans=tot(mask)
        while True:
            sub=s|low
            if sub!=mask:ans-=f(sub)*tot(mask^sub)
            if not s:break
            s=(s-1)&r
        mem[mask]=ans;return ans
    return f((1<<n)-1)
mayer=[Q(0)]*(K+1)
for n in range(1,K+1):
    for idx in product(range(3),repeat=n):
        w=Q(1)
        for i in idx:w*=weights[i]
        mayer[n]+=w*phi(idx)/factorial(n)
assert logZ==mayer

# Exact rational quaternion operations.
I=(Q(1),Q(0),Q(0),Q(0))
basis=[tuple(Q(int(i==j)) for i in range(4)) for j in range(4)]
def conj(x):return (x[0],-x[1],-x[2],-x[3])
def mul(a,b):
    w,x,y,z=a;s,u,v,h=b
    return (w*s-x*u-y*v-z*h,w*u+x*s+y*h-z*v,
            w*v-x*h+y*s+z*u,w*h+x*v-y*u+z*s)
def neg(a):return tuple(-x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
pool=[tuple(Q(s,2) for s in v) for v in product((-1,1),repeat=4)]+basis+list(map(neg,basis))
assert all(dot(v,v)==1 for v in pool)
rng=Random(134177)
n_conj=0
for a in basis[1:]:
    for b in basis[1:]:
        got=mul(mul(a,b),conj(a))
        assert got==(b if a==b else neg(b));n_conj+=1
# Haar-exact leading angular monomials on a single four-cycle: degree two
# in each site gauge, so Q8 second moment exactly equals S^3 Haar.
Q8=basis+list(map(neg,basis))
for i,j in product(range(4),repeat=2):
    assert sum(q[i]*q[j] for q in Q8)/8==Q(int(i==j),4)
def cycle_derivative(theta,at,dir):
    # Product of the four linear angular factors on I except derivative
    # of one chord in imaginary quaternion direction 'dir'.
    total=Q(0)
    for g in product(Q8,repeat=4):
        p=Q(1)
        for e in range(4):
            x=dir if e==at else I
            p*=dot(theta[e],mul(mul(g[e],x),conj(g[(e+1)%4])))
        total+=p
    return total/8**4
n_cyclic=0
for sample in range(3):
    theta=tuple(rng.choice(pool) for _ in range(4))
    for d in basis[1:]:
        assert cycle_derivative(theta,3,d)==0;n_cyclic+=1

# Exact native nonabelian plaquette insertion for closed lifted-path words;
# signs/axes may vary, including reversed stored edges. Test every adjacent
# unlike-axis swap, then cancel all steps after coordinate ordering.
origin=(0,0,0,0)
edge_values={}
def step(x,s):
    axis=abs(s)-1;direction=1 if s>0 else -1
    y=tuple(v+direction*int(i==axis) for i,v in enumerate(x))
    root=x if s>0 else y
    key=(root,axis)
    if key not in edge_values:edge_values[key]=rng.choice(pool)
    q=edge_values[key]
    return y,q if s>0 else conj(q)
def path(w,x=origin):
    out=I
    for s in w:
        x,q=step(x,s);out=mul(out,q)
    return x,out
n_words=n_swaps=0
for trial in range(128):
    w=[rng.choice((-4,-3,-2,-1,1,2,3,4)) for _ in range(rng.randrange(3,13))]
    w+=list(map(lambda x:-x,w))
    rng.shuffle(w)
    end,original=path(w);assert end==origin
    acc=I
    # Stable bubble sorting by axis; signs kept in their original axis order.
    for _ in range(len(w)):
        for j in range(len(w)-1):
            if abs(w[j])<=abs(w[j+1]):continue
            s,u=w[j:j+2];x,p=path(w[:j])
            e,old=path([s,u],x);e2,new=path([u,s],x);assert e==e2
            face=mul(old,conj(new))
            transported=mul(mul(p,face),conj(p))
            before=path(w)[1];w[j:j+2]=[u,s];after=path(w)[1]
            assert before==mul(transported,after)
            acc=mul(acc,transported);n_swaps+=1
    assert path(w)[1]==I  # one-axis balanced blocks cancel adjacent inverses
    assert acc==original
    n_words+=1

# Exact repeated-factor extraction test: four distinct labels, arbitrary
# remaining multiplicities, independent rational radius-square moments.
n_rad=0
for _ in range(256):
    b=Q(1,32); t=Q(rng.randrange(1,20),4096)
    labels=[0,1,2,3]+[rng.randrange(6) for _ in range(rng.randrange(0,9))]
    radius=[b*Q(rng.randrange(0,17),16) for _ in range(6)]
    lhs=Q(1)
    for i in labels:lhs*=radius[i]
    rhs=b**(len(labels)-4)
    for i in range(4):rhs*=radius[i]
    assert 0<=lhs<=rhs
    # Independent two-point squared-radius distribution with R²<=b²,
    # choose P(nonzero) exactly min(1,t/b²).
    prob=min(Q(1),t/(b*b));mom2=prob*b*b
    assert mom2<=t
    assert mom2**4<=t**4
    n_rad+=1
print(f"{len(pins)} immutable input blobs; {n_graph} connected incompatibility graphs, {n_intervals} Kruskal intervals, {n_subgraphs} connected subgraphs; six Mayer coefficients; {n_conj} tangent conjugations, {n_cyclic} Haar-exact cyclic tangent cancellations; {n_words} closed lifted words / {n_swaps} actual nonabelian swaps; {n_rad} repeated-factor radius controls: passed")

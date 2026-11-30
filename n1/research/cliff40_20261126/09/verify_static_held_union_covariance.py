from fractions import Fraction as F
from itertools import product
from random import Random
from functools import lru_cache
rng=Random(208)
def subsets(n):return [tuple(i for i in range(n) if m>>i&1) for m in range(2**n)]
# Exact finite positive law analogue of union conditioning and held radial
# decomposition; no claim it is the physical SU2 law or physical decay.
checks=0; graphchecks=0
for trial in range(4):
    n=3; sites=tuple(range(n)); X=list(product(range(3),repeat=n))
    supp=[(0,1),(1,2),(0,2)]; W=[{z:F(rng.randrange(1,8)) for z in product(range(3),repeat=2)} for _ in supp]
    target_flags={1} if trial%2 else set()
    weights=lambda x:[w[tuple(x[i] for i in S)] for S,w in zip(supp,W)]
    def prod(xs):
        u=F(1)
        for x in xs:u*=x
        return u
    def dens(x):return prod(weights(x))
    Z=sum(map(dens,X))
    f=lambda x:F(x[0]-1); g=lambda x:F(x[2]+1)
    true=sum(dens(x)*f(x)*g(x) for x in X)/Z-(sum(dens(x)*f(x) for x in X)/Z)*(sum(dens(x)*g(x) for x in X)/Z)
    pair_total=F(0); good_cov=F(0); mean_cov=F(0); graph_mean=F(0)
    for Btuple in subsets(n):
        B=set(Btuple)
        if not target_flags<=B: continue
        D=tuple(sorted(B)); G=tuple(i for i in sites if i not in B)
        held_idx=[k for k,S in enumerate(supp) if set(S)<=B]
        active_idx=[k for k in range(len(supp)) if k not in held_idx]
        def full(y,x):
            z=[0]*n
            for i,v in zip(D,y): z[i]=v
            for i,v in zip(G,x): z[i]=v
            return tuple(z)
        @lru_cache(None)
        def ZG(y):
            vals=[(full(y,x),prod(weights(full(y,x))[k] for k in active_idx)) for x in product(range(2),repeat=len(G))]
            z=sum(w for _,w in vals)
            ef=sum(w*f(x) for x,w in vals)/z; eg=sum(w*g(x) for x,w in vals)/z
            cov=sum(w*f(x)*g(x) for x,w in vals)/z-ef*eg
            return z,ef,eg,cov
        def held(y):return prod(weights(full(y,(0,)*len(G)))[k] for k in held_idx)
        ref=(0,)*len(D)
        # Multiplicative radial log increments, reference outside support.
        def inc(y,i,r):
            previous=set(j for j in range(i) if abs(D[j]-D[i])<=r)
            a=tuple(y[j] if j in previous or j==i else 0 for j in range(len(D)))
            b=tuple(y[j] if j in previous else 0 for j in range(len(D)))
            return ZG(a)[0]/ZG(b)[0]
        potentials=[]
        for i in range(len(D)):
            for r in (1,2):
                S=tuple(j for j in range(len(D)) if abs(D[j]-D[i])<=r)
                potentials.append((S,lambda y,i=i,r=r:inc(y,i,r)/inc(y,i,r-1)))
        for k in held_idx:
            S=tuple(D.index(i) for i in supp[k])
            potentials.append((S,lambda y,k=k:weights(full(y,(0,)*len(G)))[k]))
        # One-site factors inactive; constant ZG(ref) per replica.
        state=list(product(range(3),repeat=len(D)))
        for y in state:
            assert ZG(ref)[0]*prod(inc(y,i,0) for i in range(len(D)))*prod(P(y) for S,P in potentials)==ZG(y)[0]*held(y)
            checks+=1
        def radial_mean(y,r,site,col):
            yy=tuple(v if abs(i-site)<=r else 0 for i,v in zip(D,y))
            return ZG(yy)[col]
        def delta_mean(y,r,site,col):
            return radial_mean(y,r,site,col)-(radial_mean(y,r-1,site,col) if r else 0)
        for y,y2 in product(state,repeat=2):
            if any(i not in target_flags and y[k]!=2 and y2[k]!=2 for k,i in enumerate(D)):continue
            p=held(y)*held(y2)*ZG(y)[0]*ZG(y2)[0]/Z**2
            pair_total+=p
            ef,eg,c=ZG(y)[1:]; ef2,eg2,c2=ZG(y2)[1:]
            good_cov+=p*(c+c2)/2
            mean_cov+=p*(ef-ef2)*(eg-eg2)/2
            assert sum(delta_mean(y,r,0,1) for r in range(3))==ef
            assert sum(delta_mean(y,r,2,2) for r in range(3))==eg
            ws=[P(y)*P(y2) for S,P in potentials]; ms=[]
            for S,P in potentials:
                vals=[]
                for subset in subsets(len(S)):
                    a=list(y);b=list(y2)
                    for h in subset:a[S[h]],b[S[h]]=b[S[h]],a[S[h]]
                    vals.append(P(tuple(a))*P(tuple(b)))
                ms.append(min(vals))
            # Instead of enumerate all active edges, exact connectivity
            # via subsets; pair conditional Bernoulli probabilities.
            for E in subsets(len(potentials)):
                pE=prod((1-ms[i]/ws[i]) if i in E else ms[i]/ws[i] for i in range(len(ws)))
                if pE==0:continue
                for r,s in product(range(3),repeat=2):
                    A={k for k,i in enumerate(D) if abs(i-0)<=r}
                    C={k for k,i in enumerate(D) if abs(i-2)<=s}
                    if not A or not C:continue
                    R=set(A)
                    while True:
                        N=R|set().union(*(set(potentials[e][0]) for e in E if set(potentials[e][0])&R))
                        if N==R:break
                        R=N
                    if R&C:
                        graph_mean+=p*pE*(delta_mean(y,r,0,1)-delta_mean(y2,r,0,1))*(delta_mean(y,s,2,2)-delta_mean(y2,s,2,2))/2
                    else:
                        # Exact sign cancellation under whole reached component swap.
                        a=list(y);b=list(y2)
                        for k in R:a[k],b[k]=b[k],a[k]
                        a,b=tuple(a),tuple(b)
                        assert all(i in target_flags or a[k]==2 or b[k]==2 for k,i in enumerate(D))
                        assert delta_mean(a,r,0,1)-delta_mean(b,r,0,1)==-(delta_mean(y,r,0,1)-delta_mean(y2,r,0,1))
                        assert delta_mean(a,s,2,2)-delta_mean(b,s,2,2)==delta_mean(y,s,2,2)-delta_mean(y2,s,2,2)
                    graphchecks+=1
    assert pair_total==1 and good_cov+mean_cov==true and graph_mean==mean_cov
# Exact deterministic simple connector rarity even if activations depend on occupancy.
pathchecks=0
q=F(1,5); n=5; allD=subsets(n)
labels=[{0,1,2},{1,3},{2,4},{0,4},{3,4}]
for path in [((0,1,3),(0,1)),((0,2,4),(0,2)),((1,0,4,3),(0,3,4)),((0,4),(3,))]:
    sites,E=path
    assert len(set(sites))==len(sites) and len(set(E))==len(E)
    p=[F(1,3) for _ in labels]
    actual=F(0)
    for D in allD:
        if set(sites)<=set(D):
            mass=q**len(D)*(1-q)**(n-len(D))
            act=prod(p[e]*F(len(D),n) for e in E)
            actual+=mass*act
    assert actual<=q**len(sites)*prod(p[e] for e in E)
    pathchecks+=1
# Geodesic connector-root exact distance split on periodic max metric.
geo=0
for n in (3,4,7,8):
    P=list(product(range(n),repeat=2))
    def dist(x,y):return max(min(abs(a-b),n-abs(a-b)) for a,b in zip(x,y))
    for x,y in product(P,repeat=2):
        d=dist(x,y); z=tuple((b-a+n//2)%n-n//2 for a,b in zip(x,y))
        for k in range(d+1):
            t=tuple((a+(1 if c>=0 else -1)*min(k,abs(c)))%n for a,c in zip(x,z))
            assert dist(x,t)+dist(t,y)==d
            geo+=1
print(f'PASS {checks} held radial factor identities, {graphchecks} conditional union-swap graph controls, 4 actual finite occupancy-path bounds, {geo} connector-root geodesic controls')
# Fixed-grade factorized cumulant cancellation + product moment telescope.
from math import factorial
def partitions(S):
    if not S:
        yield []
        return
    a,*tail=S
    for P in partitions(tail):
        yield [{a}]+P
        for k in range(len(P)):
            yield [P[i]|({a} if i==k else set()) for i in range(len(P))]
grades=0
for m in range(2,7):
    I=set(range(m//2)); J=set(range(m))-I
    for _ in range(5):
        vals=[[F(rng.randrange(-5,6),7) for _ in range(m)] for _ in range(4)]
        M=lambda B:sum(prod(row[i] for i in B) for row in vals)/len(vals)
        MF=lambda B:M(B&I)*M(B&J)
        c=sum(F((-1)**(len(P)-1)*factorial(len(P)-1))*prod(MF(B) for B in P) for P in partitions(list(range(m))))
        assert c==0
        for P in partitions(list(range(m))):
            lhs=prod(M(B) for B in P)-prod(MF(B) for B in P)
            rhs=sum((M(B)-MF(B))*prod(M(C) for C in P[:i])*prod(MF(C) for C in P[i+1:]) for i,B in enumerate(P))
            assert lhs==rhs
            grades+=1
print(f'PASS {grades} fixed-grade factorized partition telescope controls')

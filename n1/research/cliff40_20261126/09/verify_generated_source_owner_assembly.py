"""Exact rational exterior, source-owner and labelled geometry regressions."""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import defaultdict
r=Random(14320801)
nt=9
theta=8
mask_theta=1<<theta
parents=(0,0,1,1,3,3,4,4)
all_phys=(1<<theta)-1
sites=range(7)
one={0:F(1)}
zero={}
def clean(a):return {k:v for k,v in a.items() if v}
def add(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return clean(c)
def scale(a,w):return clean({k:w*v for k,v in a.items()})
def mul(a,b):
    c={}
    for x,u in a.items():
        for y,v in b.items():
            if x&y:continue
            sign=(-1)**sum((y&((1<<i)-1)).bit_count() for i in range(nt) if x>>i&1)
            z=x|y;c[z]=c.get(z,F(0))+sign*u*v
    return clean(c)
def poly_sum(xs):
    a=zero
    for b in xs:a=add(a,b)
    return a
def fold(xs):
    a=one
    for b in xs:a=mul(a,b)
    return a
def exp(a):
    assert a.get(0,0)==0
    y=one;p=one
    for j in range(1,nt+1):
        p=scale(mul(p,a),F(1,j))
        y=add(y,p)
        if not p:break
    return y
def log(a):
    z=add(a,{0:F(-1)});assert z.get(0,0)==0
    p=one;y=zero
    for j in range(1,nt+1):
        p=mul(p,z)
        y=add(y,scale(p,F((-1)**(j+1),j)))
        if not p:break
    return y
def ds(a,b,n=7):
    return min(abs(a-b),n-abs(a-b))
def pi_set(I):return {p for i,p in enumerate(parents) if I>>i&1}
def degree(I):return (I&all_phys).bit_count()
def diam(I):
    p=pi_set(I)
    return max([ds(x,y) for x in p for y in p]+[0])
def weight(I,x):
    n=degree(I)
    return F(sum(1 for i,p in enumerate(parents) if I>>i&1 and p==x),n) if n else F(0)
def own(a,x,b):
    return clean({I:c*weight(I,x) for I,c in a.items() if degree(I)>0 and diam(I)<=b})
def long(a,b):
    return {I:c for I,c in a.items() if diam(I)>b}
def restrict(a,x,b):
    s=sum(1<<i for i,p in enumerate(parents) if ds(x,p)<=b)|mask_theta
    return {I:c for I,c in a.items() if not I&~s}
def randlog():
    support=[i for i in range(1,1<<nt) if i.bit_count()%2==0 and degree(i)]
    return clean({i:F(r.randrange(-3,4),r.randrange(1,5)) for i in r.sample(support,7)})
def norm(a):return sum(abs(v) for v in a.values())

# Parent-preserving linear substitution: a genuine non-permutation shear,
# and signs, all wedge products exact.
def subst(a,ts):
    y={}
    for I,c in a.items():
        z=fold(ts[i] for i in range(nt) if I>>i&1)
        y=add(y,scale(z,c))
    return y

for _ in range(220):
    logs=[randlog() for _ in range(3)]
    w=[F(r.randrange(1,6)) for _ in logs]; W=sum(w)
    P=poly_sum(scale(exp(k),u/W) for k,u in zip(logs,w))
    L=log(P);assert exp(L)==P
    b=r.randrange(4)
    local={x:log(restrict(P,x,b)) for x in sites}
    for x in sites:
        assert local[x]==restrict(L,x,b)
    owned={x:own(local[x],x,b) for x in sites}
    assert add(poly_sum(owned.values()),long(L,b))==L
    assert mul(exp(long(L,b)),fold(exp(v) for v in owned.values()))==P
    assert sum(norm(v) for v in owned.values())<=norm(L)
    # exact mismatch to DIFFERENT local resets is retained, not erased
    refs={x:restrict(randlog(),x,b) for x in sites}
    resets={x:restrict(randlog(),x,b) for x in sites}
    recovered=add(long(L,b),poly_sum(own(refs[x],x,b) for x in sites))
    recovered=add(recovered,poly_sum(own(add(resets[x],scale(refs[x],-1)),x,b) for x in sites))
    recovered=add(recovered,poly_sum(own(add(local[x],scale(resets[x],-1)),x,b) for x in sites))
    assert recovered==L
    # Same-parent source bases change; owner weights commute.
    i,j=r.choice([(0,1),(2,3),(4,5),(6,7)])
    ts=[{1<<k:F(1)} for k in range(nt)]
    ts[i]={1<<i:F(1),1<<j:F(2)}
    ts[j]=scale(ts[j],-1)
    Lt=subst(L,ts)
    for x in sites:
        assert own(Lt,x,b)==subst(own(L,x,b),ts)
print("PASS 220 same-law exterior log/restrict/owner, local mismatch, and parent-fiber equivariance fixtures")

# Negative: separate block logs do not equal the same-law log.
# Equal-probability correlated sign of two disjoint degree-two monomials.
a={3:F(1)};b={12:F(1)};H=add(a,b)
L=log(scale(add(exp(H),exp(scale(H,-1))),F(1,2)))
assert L==mul(a,b) and scale(add(H,scale(H,-1)),F(1,2))==zero
# Owner generally is not multiplicative: one factor has x0, one x1.
assert own(mul(a,b),0,3)!=(mul(own(a,0,3),own(b,0,3)))
print("PASS 2 negative controls: conditional-log cumulant and owner nonmultiplicativity")

# Native complete geometric read labels with separately fixed label identity.
# Each label's input monomial uses only its Y; changing an outside read
# changes a label only if its complete support reaches outside the local pad.
for _ in range(250):
    b=r.randrange(1,4)
    vs=[F(r.randrange(-4,5),r.randrange(1,5)) for x in sites]
    labels=[]
    for j in range(40):
        z=r.randrange(7);walk=[z]
        for t in range(r.randrange(1,9)):
            z=(z+r.choice([-1,0,1]))%7;walk.append(z)
        Y=set(walk)
        avail=[i for i,p in enumerate(parents) if p in Y]
        if not avail:continue
        k=r.randrange(1,min(4,len(avail))+1)
        I=sum(1<<i for i in r.sample(avail,k))
        e=k%2
        J=I|(mask_theta if e else 0)
        c=F(r.randrange(-3,4),r.randrange(1,5))
        reads=r.sample(walk,min(3,len(walk)))
        def f(v):
            q=c
            for i in reads:q*=v[i]
            return q
        # standalone actual scalar coefficient evaluation before collection
        g=f(vs)
        vx=[[v if ds(q,x)<=b else F(0) for q,v in enumerate(vs)] for x in sites]
        gx=[f(v) for v in vx]
        labels.append((J,Y,len(walk),g,gx))
    K=zero; shorts={x:{} for x in sites}; boundary=zero
    Kh={x:{} for x in sites}; price=defaultdict(F); error=defaultdict(F)
    E=zero
    rr=F(3,4)
    for I,Y,length,g,gx in labels:
        K=add(K,{I:g})
        assert max(ds(x,y) for x in Y for y in Y)<=length
        sup=max([abs(g)]+[abs(v) for v in gx])
        for o in Y: price[(degree(I),o)]+=sup*rr**(-length)
        for x in sites:
            w=weight(I,x)
            if not w:continue
            if all(ds(x,y)<=b for y in Y):
                shorts[x]=add(shorts[x],{I:w*g})
                assert gx[x]==g
            else: boundary=add(boundary,{I:w*g})
        for x in sites:
            if diam(I)<=b and weight(I,x):
                Kh[x]=add(Kh[x],{I:weight(I,x)*gx[x]})
                E=add(E,{I:weight(I,x)*(g-gx[x])})
                if gx[x]!=g:
                    assert any(ds(x,y)>b for y in Y)
                    assert length>b
                    for o in Y:error[(degree(I),o)]+=weight(I,x)*abs(g-gx[x])
            elif diam(I)>b:
                # count once, not per owner
                pass
        if diam(I)>b:
            E=add(E,{I:g})
            assert length>b
            for o in Y:error[(degree(I),o)]+=abs(g)
    assert add(poly_sum(shorts.values()),boundary)==K
    Krec=poly_sum(Kh.values())
    diff=add(K,scale(Krec,-1))
    assert diff==E
    for d,o in error:
        assert error[(d,o)]<=2*price[(d,o)]*rr**b
    strong=sum(max([v for (k,o),v in price.items() if k==d]+[F(0)]) for d in range(1,theta+1))
    strongerr=sum(max([v for (k,o),v in error.items() if k==d]+[F(0)]) for d in range(1,theta+1))
    assert strongerr<=2*strong*rr**b
print("PASS 250 complete raw-label partitions/truncated equal reads/global grade-sum-before-root-max reserves")

# Literal odd source/fermion Wick signs: four external physical generators,
# ONE theta, four internal lambda. Each original row is positive physical
# degree, with retained direct, linear, cubic and marked 0/2/4 legs.
from itertools import combinations
from math import factorial
from functools import lru_cache

def partitions(xs):
    if not xs:
        yield []
        return
    a,*tail=xs
    for p in partitions(tail):
        yield [[a]]+[v[:] for v in p]
        for j in range(len(p)):
            yield [([a]+v) if i==j else v[:] for i,v in enumerate(p)]

@lru_cache(None)
def pairings(n):
    if n==0:return ((1,()),)
    if n%2:return ()
    out=[]
    for j in range(1,n):
        rest=[i for i in range(1,n) if i!=j]
        for sign, ps in pairings(n-2):
            out.append(((-1)**(j-1)*sign,((0,j),)+tuple((rest[a],rest[b]) for a,b in ps)))
    return tuple(out)

def pf_indices(ind,G):
    return sum(F(sign)*prodnum(G[ind[a]][ind[b]] for a,b in ps)
               for sign,ps in pairings(len(ind)))
def prodnum(xs):
    a=F(1)
    for x in xs:a*=x
    return a
def wick(a,G):
    out={}
    for I,c in a.items():
        ext=I&31
        ind=[i for i in range(4) if (I>>(i+5))&1]
        out[ext]=out.get(ext,F(0))+c*pf_indices(tuple(ind),G)
    return clean(out)
def rowpoly(row):
    I,ls,c=row
    return {I|sum(1<<(i+5) for i in ls):c}
def connected(n,owners,ps):
    reached={0}; more=True
    while more:
        more=False
        for a,b in ps:
            x,y=owners[a],owners[b]
            if x in reached and y not in reached:reached.add(y);more=True
            if y in reached and x not in reached:reached.add(x);more=True
    return len(reached)==n
def connlog(rows,G):
    H=zero
    for n in range(1,len(rows)+1):
        for R in combinations(rows,n):
            I=0;ls=[];own=[];c=F(1);prev_l=0
            for j,(J,leg,coef) in enumerate(R):
                if I&J:c=F(0);break
                # Actual permutation: previous lambda pass current exterior;
                # then reorder external-only source monomial.
                inv=sum((J&((1<<i)-1)).bit_count() for i in range(5) if I>>i&1)
                c*=coef*(-1)**(prev_l*J.bit_count()+inv)
                I |= J
                ls.extend(leg);own.extend([j]*len(leg));prev_l+=len(leg)
            if not c:continue
            v=F(0)
            for sign,ps in pairings(len(ls)):
                if connected(n,own,ps):
                    v+=F(sign)*prodnum(G[ls[a]][ls[b]] for a,b in ps)
            if v:H=add(H,{I:c*v})
    return H
def cov():
    G=[[F(0) for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(i):
            G[i][j]=F(r.randrange(-4,5),r.randrange(1,5));G[j][i]=-G[i][j]
    return G

for _ in range(60):
    # source generators 0,1 retained or current; 2,3 current; theta index4.
    # Every row coefficient varies with the same scalar atom U.
    vals=[]; Hs=[]
    for U in range(3):
        G=cov();rr=[(1<<i,(r.randrange(4),),F(r.randrange(-3,4),2)) for i in range(4)]
        rr += [(1<<2,tuple(sorted(r.sample(range(4),3))),F(r.randrange(-3,4),3)),
               (3,(),F(r.randrange(-3,4),2)),
               ((1<<3)|(1<<4),tuple(sorted(r.sample(range(4),r.choice([0,2,4])))),F(r.randrange(-3,4),3))]
        V=poly_sum(rowpoly(x) for x in rr)
        P=wick(exp(V),G)
        H=log(P);assert connlog(rr,G)==H
        vals.append(P);Hs.append(H)
    weights=[F(1,6),F(1,3),F(1,2)]
    P=poly_sum(scale(x,a) for x,a in zip(vals,weights))
    L=log(P)
    # Outer actual scalar cumulants finite by positive source degree.
    moments={0:one}
    for n in range(1,5):
        moments[n]=poly_sum(scale(fold([H]*n),p) for H,p in zip(Hs,weights))
    cumul={}
    for n in range(1,5):
        ksum=poly_sum(scale(fold(moments[len(B)] for B in pi),
                              (-1)**(len(pi)-1)*factorial(len(pi)-1))
                      for pi in partitions(list(range(n))))
        cumul=add(cumul,scale(ksum,F(1,factorial(n))))
    assert cumul==L
print("PASS 60 actual source/internal signed Wick connected-log tests (180 fixed-U), then same-law scalar cumulant log")

# Literal positive total denominator cleared in partition cumulants, (21).
for _ in range(300):
    m=r.randrange(1,6)
    weights=[F(r.randrange(1,6),r.randrange(1,5)) for j in range(4)]
    Z=sum(weights)
    h=[[F(r.randrange(-5,6),r.randrange(1,5)) for j in range(4)] for i in range(m)]
    def num(B):
        return sum(w*prodnum(h[i][j] for i in B) for j,w in enumerate(weights))
    K=F(0);KL=F(0)
    for pi in partitions(list(range(m))):
        c=F((-1)**(len(pi)-1)*factorial(len(pi)-1))
        a=prodnum(num(B) for B in pi)
        K+=c*a/Z**len(pi)
        KL+=c*Z**(m-len(pi))*a
    assert Z**m*K==KL
print("PASS 300 exact division-free positive-total partition cumulants")

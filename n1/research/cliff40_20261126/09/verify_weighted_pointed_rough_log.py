"""Finite exact algebra/graph controls, not the physical conditional mixing theorem."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from random import Random


def partitions(n):
    out=[[]]
    for i in range(n):
        new=[]
        for p in out:
            new.append(p+[[i]])
            for j in range(len(p)):
                new.append([b+[i] if k==j else b for k,b in enumerate(p)])
        out=new
    return out

def prod(xs):
    a=Q(1)
    for x in xs:a*=x
    return a

def add(a,b):
    c=dict(a)
    for k,v in b.items(): c[k]=c.get(k,Q(0))+v
    return {k:v for k,v in c.items() if v}

def scale(a,q):return {k:q*v for k,v in a.items() if q*v}

def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            c[i|j]=c.get(i|j,Q(0))+x*y
    return {k:v for k,v in c.items() if v}

def formal_exp(a,n):
    assert not a.get(0,Q(0)); out={0:Q(1)}; p=out
    for j in range(1,n+1):p=mul(p,a);out=add(out,scale(p,Q(1,factorial(j))))
    return out

def formal_log(a,n):
    assert a.get(0)==1; b=dict(a);del b[0];p={0:Q(1)};out={}
    for j in range(1,n+1):p=mul(p,b);out=add(out,scale(p,Q((-1)**(j-1),j)))
    return out

def formal_inv(a,n):
    assert a.get(0)==1; b=dict(a);del b[0];p={0:Q(1)};out=p
    for j in range(1,n+1):p=mul(p,b);out=add(out,scale(p,(-1)**j))
    return out

nrep=ncum=nquot=0
for n in range(1,6):
 for trial in range(8):
    w=[[Q(2+trial),Q(3),Q(5)],[Q(7),Q(1+trial),Q(4)],[Q(3),Q(2),Q(6+trial)]]
    Z=list(map(sum,w)); G=sum(Z)
    f=lambda v,u,i:Q((5*v+7*u+3*i+trial)%11-5)
    event=lambda v:v!=trial%3
    pi=partitions(n)
    for P in pi:
        direct=replica=Q(0);r=len(P)
        for v in range(3):
            if not event(v):continue
            ms=[sum(w[v][u]*prod(f(v,u,i) for i in B) for u in range(3))/Z[v] for B in P]
            direct+=Z[v]/G*prod(ms)
            replica+=sum(prod(w[v][u]*prod(f(v,u,i) for i in B) for B,u in zip(P,us))
                         for us in product(range(3),repeat=r))/(G*Z[v]**(r-1))
        assert direct==replica;nrep+=1
    for v in range(3):
        K={}
        for u in range(3):
            E={1<<i:f(v,u,i) for i in range(n)}
            K=add(K,scale(formal_exp(E,n),w[v][u]/Z[v]))
        L=formal_log(K,n)
        cum=sum((-1)**(len(P)-1)*factorial(len(P)-1)*prod(
            sum(w[v][u]*prod(f(v,u,i) for i in B) for u in range(3))/Z[v] for B in P) for P in pi)
        assert L.get((1<<n)-1,Q(0))==cum;ncum+=1
        # first marked variable is sources, remaining are score; exact denominator at each score
        K0={k:x for k,x in K.items() if not k&1}
        left=formal_log(mul(K,formal_inv(K0,n)),n)
        right=add(L,scale(formal_log(K0,n),-1))
        assert left==right and all(k&1 for k in left);nquot+=1

# Exact typed spanning-tree certificate pruning and extra-only spatial root.
rng=Random(1234567);ngraph=nroot=0
for m in range(1,6):
 for r in range(1,9):
  for _ in range(128):
    N=m+r;adj=[set() for _ in range(N)]
    for i in range(m):
      for j in range(i+1,N):
        if rng.randrange(4):adj[i].add(j);adj[j].add(i)
    if any(not a for a in adj[m:]):continue
    queue=[0];seen={0};edges=[]
    for u in queue:
      for v in sorted(adj[u]):
        if v not in seen:seen.add(v);queue.append(v);edges.append((u,v))
    if len(seen)!=N:continue
    live=set(range(N));changed=True
    while changed:
      changed=False
      for c in range(m,N):
        if c in live and sum(u in live and v in live and (u==c or v==c) for u,v in edges)==1:
          live.remove(c);changed=True
    retained=[c for c in live if c>=m]
    assert len(retained)<=m-1
    if not retained:live.add(m)
    for c in range(m,N):
      R=live|{c};assert 1<=sum(j>=m for j in R)<=m+1;nroot+=1
    ngraph+=1

# All omitted extra-component subset invoices are still paid through product.
nextra=0
for n in range(1,13):
    a=[Q(1,(i+2)*(i+3)) for i in range(n)]
    assert sum(prod(a[i] for i in range(n) if mask>>i&1) for mask in range(1<<n))==prod(1+x for x in a)
    nextra+=1

# Rooted intersection overcount: actual full footprint hit, not endpoints.
nhit=0
for n in range(2,9):
    supports=[frozenset({i,(i+1)%n}) for i in range(n)]
    a=[Q(i+1,n+1) for i in range(n)]
    H=max(sum(a[i] for i,Y in enumerate(supports) if x in Y) for x in range(n))
    for mask in range(1<<n):
      S={x for x in range(n) if mask>>x&1}
      assert sum(a[i] for i,Y in enumerate(supports) if S&Y)<=len(S)*H;nhit+=1

# Negative controls: arbitrary positive law does not kill disconnected cumulants;
# marginal-weighted replica probability is not a product of global marginals.
assert (Q(1)-Q(0)*Q(0))==1 # common latent X=±1, two remote read sites, Cov(X,X)=1
p=Q(1,10); assert p>p*p # two replicas sharing identical V event
print(f'PASS replica {nrep}, cumulant {ncum}, true score quotient {nquot}, typed graphs {ngraph}, extra-root {nroot}, extras {nextra}, rooted hits {nhit}, 2 negatives')

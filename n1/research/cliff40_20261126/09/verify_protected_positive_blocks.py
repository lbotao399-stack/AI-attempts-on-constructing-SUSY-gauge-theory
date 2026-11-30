"""Exact rational finite conditional/block/geometry controls (not SU2 simulation)."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def prod(xs):
    out=Q(1)
    for x in xs:out*=x
    return out

def subsets(S):
    S=tuple(S)
    for m in range(1<<len(S)):
        yield tuple(S[i] for i in range(len(S)) if m>>i&1)

n=12
A=(frozenset({0}),frozenset({4}),frozenset({8}))
P=(frozenset({11,0,1}),frozenset({3,4,5}),frozenset({7,8,9}))
anchors=[0,4,8]
X=[frozenset(x) for x in ({0,2},{0,4,2},{4,8,10},{0,8},{8,6},{4,6})]
J=[frozenset(i for i,B in enumerate(A) if Xw&B) for Xw in X]
Y=[S|frozenset().union(*(P[i] for i in ids)) for S,ids in zip(X,J)]

# Strict positive strong local weights and signed small residual factors.
def base(i,x): return Q(1+((i+1)*sum(x[j] for j in P[i])+2*x[anchors[i]])%7,2)
def v(w,x): return Q(((w+2)*sum(x[j] for j in X[w])+w)%7-3,29)
def full(I,x):
    return prod(base(i,x) for i in I)*prod(1+v(w,x) for w in range(len(X)) if I&J[w])
def configs(I,y):
    for bits in product((0,1), repeat=len(I)):
        x=list(y)
        for i,b in zip(sorted(I),bits):x[anchors[i]]=b
        yield tuple(x)
def Zi(i,y): return sum(base(i,x) for x in configs({i},y))/2

def base_expect(I,y,fn):
    return sum(prod(base(i,x)/Zi(i,y) for i in I)*fn(x) for x in configs(I,y))/2**len(I)

def overlap_components(S):
    left=set(S);out=[]
    while left:
        x=min(left);left.remove(x);C={x};q=[x]
        for u in q:
            for z in sorted(left):
                if J[u]&J[z]:left.remove(z);q.append(z);C.add(z)
        out.append(C)
    return out

npartition=ncompat=nmarks=ncomponents=0
rng=Random(1024)
for trial in range(16):
    y=tuple(rng.randrange(2) for _ in range(n))
    for I0 in subsets(range(3)):
        I=set(I0)
        direct=sum(full(I,x) for x in configs(I,y))/2**len(I)
        norm=prod(Zi(i,y) for i in I)
        active=[w for w in range(len(X)) if I&J[w]]
        terms=[]
        for S in subsets(active):
            t=base_expect(I,y,lambda x:prod(v(w,x) for w in S))
            parts=overlap_components(S)
            grouped=prod(base_expect(I&set().union(*(J[w] for w in C)),y,
                                     lambda x:prod(v(w,x) for w in C)) for C in parts)
            assert t==grouped;ncomponents+=1
            terms.append(t)
            # local parameter support: all used block normalizers + raw reads
            ids=set().union(*(J[w] for w in S)) if S else set()
            support=set().union(*(Y[w] for w in S)) if S else set()
            I2=(I&ids)|{i for i in range(3) if i not in ids and rng.randrange(2)}
            y2=tuple(y[j] if j in support else 1-y[j] for j in range(n))
            t2=base_expect(I2,y2,lambda x:prod(v(w,x) for w in S))
            assert t==t2;ncompat+=1
        assert direct==norm*sum(terms) and direct>0;npartition+=1
        # Actual normalized 2-mark conditional cumulant via residual expansion.
        Fs=(lambda x:Q(x[0]+2*x[4]-1),lambda x:Q(2*x[8]+x[2]))
        def moment(S):
            f=lambda x:prod(Fs[j](x) for j in S)
            actual=sum(full(I,x)*f(x) for x in configs(I,y))/2**len(I)/direct
            marked=sum(base_expect(I,y,lambda x:prod(v(w,x) for w in T)*f(x)) for T in subsets(active))/sum(terms)
            assert actual==marked
            return actual,marked
        a,b=moment((0,));c,d=moment((1,));e,f=moment((0,1));assert e-a*c==f-b*d;nmarks+=1

# Variable-radius packing in actual periodic max-distance 1/2 dimensions.
# Random raw connected cover chains; choose protected anchor points only
# when their disjoint protection balls fit.
def dist(x,y,N):return max(min((a-b)%N,(b-a)%N) for a,b in zip(x,y))
npacking=nsingle=0
for dim in (1,2):
 for b in (1,2,3):
  N=71
  for _ in range(100):
    centers=[tuple(rng.randrange(N) for _ in range(dim))]
    for j in range(16):
      centers.append(tuple((x+rng.randint(-2*b-1,2*b+1))%N for x in centers[-1]))
    anchors2=[];radii=[]
    for x in centers[::2]:
      ri=rng.randint(b,5*b+1)
      if all(dist(x,y,N)>ri+rj for y,rj in zip(anchors2,radii)):
        anchors2.append(x);radii.append(ri)
    if len(anchors2)>=2:
      assert sum(1+(ri-b)//(2*b+1) for ri in radii)<=len(set(centers));npacking+=1
    x=centers[0];ri=rng.randint(b,6*b+3)
    if any(dist(x,z,N)>ri for z in centers):
      assert 1+(ri-b)//(2*b+1)<=len(set(centers));nsingle+=1

# Full enlarged root bound, including roots only inside added protection halo.
nhit=0
for eps in (Q(1,3),Q(1,11),Q(1,101)):
  d=[eps/(1+len(T)) for T in P]
  strong=[Q(w+1,11) for w in range(len(X))]
  for only_multi in (False,True):
    W=[w for w in range(len(X)) if len(J[w])>=(2 if only_multi else 1)]
    H=max(sum(strong[w] for w in W if x in X[w]) for x in range(n))
    weak=[strong[w]*prod(d[i] for i in J[w]) for w in range(len(X))]
    for x in range(n):
      assert sum(weak[w] for w in W if x in Y[w])<=2*H*eps**(2 if only_multi else 1);nhit+=1

nprice=0
for m in range(1,8):
    b=[Q(1+j,2+j*j) for j in range(m)]
    eta=Q(1,24);theta=[eta/(m*v) for v in b]
    assert sum(t*v for t,v in zip(theta,b))==eta
    assert prod(1/t for t in theta)==(m/eta)**m*prod(b);nprice+=1

# A held-collar mixture can generate nonzero covariance despite exact
# independent conditional blocks. Generic negative, not a physical SU2 claim.
a=Q(1,2)
E_xy=Q(0);Ex=Ey=Q(0)
for y,x1,x2 in product((-1,1),repeat=3):
    w=Q(1,2)*(1+x1*y*a)/2*(1+x2*y*a)/2
    E_xy+=w*x1*x2;Ex+=w*x1;Ey+=w*x2
assert Ex==Ey==0 and E_xy==a*a
print(f'PASS actual conditional toy partitions {npartition}, overlap components {ncomponents}, parameter compatible {ncompat}, marked covariance {nmarks}, multi packing {npacking}, singleton packing {nsingle}, enlarged root {nhit}, marker invoice {nprice}, mixture negative 1')

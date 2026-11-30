"""Exact fixed-order algebra/geometry checks; not simulated physical SU2."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import factorial
from random import Random


def prod(xs):
    a=Q(1)
    for x in xs:a*=x
    return a

def partitions(n):
    out=[[]]
    for i in range(n):
      new=[]
      for p in out:
        new.append(p+[[i]])
        for j in range(len(p)):new.append([b+[i] if k==j else b for k,b in enumerate(p)])
      out=new
    return out

def d(x,y,n): return min((x-y)%n,(y-x)%n)
def path(x,y,n):
    step=1 if (y-x)%n <= (x-y)%n else -1
    return tuple((x+i*step)%n for i in range(d(x,y,n)+1))
def mst(S,n):
    m=len(S);a=list(range(m));E=[]
    def root(i):
        while a[i]!=i:i=a[i]
        return i
    candidates=[]
    for i,j in combinations(range(m),2):
        length,u,v=min((d(u,v,n),u,v) for u in S[i] for v in S[j])
        candidates.append((length,i,j,u,v))
    for z,i,j,u,v in sorted(candidates):
        x,y=root(i),root(j)
        if x!=y:a[x]=y;E.append((z,i,j,u,v))
    assert len(E)==m-1
    return E

rng=Random(617);ncut=npath=ncover=ncum=ninter=nrough=ntree=0
for n in (12,16,24):
 for m in range(2,7):
  for _ in range(80):
    S=[{(x+j)%n for j in range(rng.randrange(1,4))} for x in (rng.randrange(n) for _ in range(m))]
    E=mst(S,n);L=sum(e[0] for e in E);big=max(E)
    D,i,j,u,v=big
    other=[e for e in E if e!=big];I={i};todo=[i]
    for q in todo:
      for _,a,b,*_ in other:
        if a==q and b not in I:I.add(b);todo.append(b)
        if b==q and a not in I:I.add(a);todo.append(a)
    assert j not in I and len(I)>0
    assert all(min(d(u,v,n) for u in S[a] for v in S[b])>=D for a in I for b in range(m) if b not in I)
    assert L<=(m-1)*D;ncut+=1
    for D,i,j,u,v in E:
      P=path(u,v,n)
      for z in P:assert D==d(u,z,n)+d(z,v,n);npath+=1
      # Padded actual path balls, radius B and centers every B-R steps.
      for B,R in ((2,1),(3,1),(4,2)):
        step=B-R;centers=list(P[::step]);
        if centers[-1]!=P[-1]:centers.append(P[-1])
        assert len(centers)<=Q(2)+Q(D,step)
        padded={x for x in range(n) if min(d(x,z,n) for z in P)<=R}
        assert all(min(d(x,z,n) for z in centers)<=B for x in padded);ncover+=1

# Actual mixed cumulant telescoped against fictitious independent group moments.
for m in range(2,7):
 for _ in range(30):
    split=rng.randrange(1,m);I=set(range(split));J=set(range(split,m))
    w=[Q(rng.randrange(1,7)) for _ in range(5)];Z=sum(w);w=[x/Z for x in w]
    F=[[Q(rng.randrange(-5,6)) for _ in range(m)] for _ in w]
    a=[max(abs(f[i]) for f in F) for i in range(m)]
    M=lambda B:sum(wt*prod(f[i] for i in B) for wt,f in zip(w,F))
    fake=lambda B:M(set(B)&I)*M(set(B)&J)
    actual=zero=telescope=bound=Q(0)
    for P in partitions(m):
      sign=(-1)**(len(P)-1)*factorial(len(P)-1)
      A=[M(B) for B in P];B0=[fake(B) for B in P]
      actual+=sign*prod(A);zero+=sign*prod(B0)
      for k,block in enumerate(P):
        term=prod(A[:k])*(A[k]-B0[k])*prod(B0[k+1:]);telescope+=sign*term
        rest=set(range(m))-set(block)
        bound+=abs(sign)*abs(A[k]-B0[k])*prod(a[i] for i in rest)
    assert zero==0 and actual==telescope and abs(actual)<=bound;ncum+=1

# Rare amplitude interpolation must be joint, not multiplication of marginals.
for _ in range(500):
    w=[Q(rng.randrange(1,8)) for _ in range(8)];Z=sum(w);w=[x/Z for x in w]
    A=[Q(rng.randrange(0,10),rng.randrange(1,9)) for _ in w];event=[rng.randrange(2) for _ in w]
    EA=sum(x*y for x,y in zip(w,A));P=sum(x for x,e in zip(w,event) if e)
    joint=sum(x*y for x,y,e in zip(w,A,event) if e)
    assert joint<=EA and joint<=max(A)*P and joint**2<=EA*max(A)*P;ninter+=1

# Positive enumeration of all attached component collections and extra-only root.
for n in (7,9):
 for _ in range(100):
    hull={rng.randrange(n) for _ in range(3)};root=rng.randrange(n)
    C=[]
    while len(C)<6:
        u=rng.randrange(n);S=frozenset((u+j)%n for j in range(1,rng.randrange(2,5)))
        if S not in C:C.append(S)
    aa=[Q(1,5)**len(S) for S in C];ids=[i for i,S in enumerate(C) if S&hull]
    total=Q(0);extra=Q(0)
    for mask in range(1<<len(ids)):
        if not mask:continue
        I=[ids[i] for i in range(len(ids)) if mask>>i&1]
        t=prod(aa[i] for i in I);total+=t
        if any(root in C[i] for i in I):extra+=t
    p=prod(1+aa[i] for i in ids)
    assert total==p-1
    assert extra<=p*sum(aa[i] for i in ids if root in C[i])
    # root overcount by |C| candidate intersections (all actual root labels retained)
    assert extra<=p*sum(len(C[i])*aa[i] for i in ids if root in C[i]);nrough+=1

# Actual rooted sum over deterministic MST bridges for small finite alphabets.
# Use all tree shapes and roots overcounted by the explicit child-sum budget.
for n in (5,7):
  atoms=[{i,(i+1)%n} for i in range(n)];a=[Q(i+1,n+1) for i in range(n)]
  H=max(sum(a[i] for i,S in enumerate(atoms) if x in S) for x in range(n))
  q=Q(1,3);Dq=sum(q**d(0,x,n) for x in range(n))
  for m in (2,3,4):
    rooted=[Q(0) for _ in range(n)]
    for tup in product(range(n),repeat=m):
        S=[atoms[i] for i in tup];E=mst(S,n);L=sum(e[0] for e in E)
        Y=set().union(*S)
        for _,_,_,u,v in E:Y.update(path(u,v,n))
        wt=prod(a[i] for i in tup)*q**L
        for x in Y:rooted[x]+=wt
    trees=m**(2*(m-1))
    bound=trees*H**m*(m*(2*Dq)**(m-1)+(m-1)*2**(m-2)*Dq**m)
    assert max(rooted)<=bound;ntree+=1
print(f'PASS MST cuts {ncut}, geodesic roots {npath}, padded cover {ncover}, cumulant telescopes {ncum}, rare interpolation {ninter}, extras {nrough}, rooted tuple sums {ntree}')

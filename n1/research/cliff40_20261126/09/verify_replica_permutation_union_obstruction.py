"""Exact finite partition/color and union controls; toy laws are not physical SU2."""
from itertools import product,permutations,combinations
from fractions import Fraction as Q
from math import factorial,comb
from random import Random
from functools import lru_cache

@lru_cache(None)
def parts(n):
    out=[()]
    for i in range(n):
        new=[]
        for p in out:
            new.append(p+((i,),))
            for j in range(len(p)):new.append(tuple(b+(i,) if k==j else b for k,b in enumerate(p)))
        out=new
    return tuple(out)
def mu(p):return (-1)**(len(p)-1)*factorial(len(p)-1)
def fall(n,k):
    a=1
    for j in range(k):a*=n-j
    return a
def prod(xs):
    a=1
    for x in xs:a*=x
    return a

# Every disconnected restriction partition has total Möbius coefficient zero;
# integer color counts also agree. Includes 3+ groups.
colors=restrictions=0
for m in range(2,8):
    groups_list=[[set(range(k)),set(range(k,m))] for k in range(1,m)]
    if m>=3:groups_list.append([{0},{1},set(range(2,m))])
    for groups in groups_list:
        counts={}
        for p in parts(m):
            r=tuple(tuple(sorted(tuple(i for i in b if i in G) for b in p if set(b)&G)) for G in groups)
            counts.setdefault(r,[]).append(p)
        for r,L in counts.items():
            assert sum(mu(p) for p in L)==0;restrictions+=1
            for N in range(m,m+3):
                assert prod(fall(N,len(x)) for x in r)==sum(fall(N,len(p)) for p in L);colors+=1

# Actual finite raw m-replica graph expansion, all disconnected graph
# contributions cancel exactly, including repeated mark support.
def kernel(X,marks):
    m=len(X);out=Q(0)
    for p in parts(m):
      s=0
      for c in permutations(range(m),len(p)):
        s+=prod((i+1)*(2*X[c[j]][marks[i]]-1) for j,B in enumerate(p) for i in B)
      out+=Q(mu(p)*s,fall(m,len(p)))
    return out
mat=((2,5),(3,7))
def edge_w(X,e):
    a,b=e;return prod(mat[x[a]][x[b]] for x in X)
def edge_min(X,e):
    # Only relative permutation needed for initial all-replica weight.
    m=len(X);a,b=e
    return min(prod(mat[X[i][a]][X[p[i]][b]] for i in range(m)) for p in permutations(range(m)))
ngraph=nraw=0
for n,m,marks in ((2,2,(0,1)),(2,3,(0,1,0)),(2,4,(0,1,0,1)),(3,3,(0,1,2))):
    E=[(i,i+1) for i in range(n-1)];states=list(product((0,1),repeat=n));weights=[prod(mat[x[a]][x[b]] for a,b in E) for x in states];Z=sum(weights)
    M=lambda B:sum(Q(w,Z)*prod((i+1)*(2*x[marks[i]]-1) for i in B) for x,w in zip(states,weights))
    actual=sum(mu(p)*prod(M(B) for B in p) for p in parts(m))
    accum=[Q(0) for _ in range(1<<len(E))];norm=[Q(0) for _ in accum];raw=Q(0)
    for X in product(states,repeat=m):
        K=kernel(X,marks);W=[edge_w(X,e) for e in E];lo=[edge_min(X,e) for e in E]
        raw+=K*prod(W)
        for mask in range(len(accum)):
            measure=prod(W[i]-lo[i] if mask>>i&1 else lo[i] for i in range(len(E)))
            accum[mask]+=K*measure;norm[mask]+=measure
        nraw+=1
    assert raw/Z**m==actual and sum(accum)==raw and sum(norm)==Z**m
    for mask in range(len(accum)-1):assert accum[mask]==0;ngraph+=1
    assert abs(actual)<=sum(abs(mu(p)) for p in parts(m))*factorial(m)*norm[-1]/Z**m

# True positive finite energy ratio and all-site union lower (sites correlated).
rng=Random(178);nfinite=nunion=0
for _ in range(400):
    w=[Q(rng.randrange(1,20),rng.randrange(1,10)) for i in range(8)]
    B=[i for i in range(8) if rng.randrange(2)]
    assert sum(w[i] for i in B)/sum(w)>=Q(len(B),8)*min(w)/max(w);nfinite+=1
for n in range(2,6):
    states=list(product((0,1),repeat=n));w=[Q(rng.randrange(1,20)) for x in states];Z=sum(w);w=[x/Z for x in w]
    delta=min(sum(y for x,y in zip(states,w) if x[i]) for i in range(n))
    for m in (1,2,3,5,10,20):
      P=Q(0)
      for mask in range(1<<n):
        holes=sum(y for x,y in zip(states,w) if all(not x[i] for i in range(n) if mask>>i&1))
        P+=(-1)**mask.bit_count()*holes**m
      assert P>=1-n*(1-delta)**m;nunion+=1

# Bernoulli polynomial leading coefficient, arbitrary fixed r-sample kernel.
npoly=0
for m in range(2,8):
    c=[0]*(m+1)
    for p in parts(m):c[len(p)]+=mu(p)
    assert c[m]==(-1)**(m-1)*factorial(m-1)
    for r in range(1,m):
      q=[0]*(m+1)
      for x in product((0,1),repeat=r):
        k=sum(x);value=rng.randrange(-9,10)
        for j in range(r-k+1):q[k+j]+=value*(-1)**j*comb(r-k,j)
      assert q[m]==0;npoly+=1

# Common environment colored rare path event lower with positive conditional law.
ncolorrare=0
for pi in (Q(1,4),Q(1,16),Q(1,32)):
 for q in range(2,7):
  for k in range(1,6):
    t=pi/4;rare=pi**k
    for j in range(1,q*k+1):
      special=rare/Q(2*q) if j<=k else Q(0)
      assert (1-rare/2)*t**j+special<=pi**j
    colored=rare*(t**k/2+Q(1,2*q))**q+(1-rare)*(t**k)**q
    assert colored>=rare/Q((2*q)**q);ncolorrare+=1

# Noncommuting overlapping-pair minima (generic positive three-site factor).
M=[[[13,12,3],[1,9,12],[3,7,10]],[[3,12,10],[10,9,11],[8,7,1]],[[10,5,5],[9,11,12],[1,1,2]]]
def W(X):return prod(M[X[0][i]][X[1][i]][X[2][i]] for i in range(3))
def sw(a,i,j):b=list(a);b[i],b[j]=b[j],b[i];return tuple(b)
def J(f,i,j):return lambda X:min(f(tuple(sw(a,i,j) if mask>>k&1 else a for k,a in enumerate(X))) for mask in range(8))
X=((0,1,2),)*3;XX=(sw(X[0],0,1),X[1],X[2]);F=J(W,0,1);G=J(F,1,2)
assert F(X)==F(XX)==24 and G(X)==5 and G(XX)==10
print(f'PASS restriction {restrictions}, color counts {colors}, raw configurations {nraw}, disconnected graphs {ngraph}, finite-energy {nfinite}, all-site unions {nunion}, degree no-go {npoly}, colored rarity {ncolorrare}, overlapping minima negative 1')

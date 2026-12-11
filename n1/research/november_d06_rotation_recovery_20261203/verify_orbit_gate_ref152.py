"""Standalone exact three-state, two-seam, labelled Gibbs chain; not Wilson data."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from functools import lru_cache
from math import prod
P=list(permutations(range(3))); I=range(3); pair=list(combinations(I,2))
# Absolute scales are immaterial. Row/col tilts and different right directions break symmetries.
K=([ [15,11,1], [1,14,13], [9,1,12] ], [[12,1,11],[15,9,1],[1,14,12]])
L=[[2,3,5],[7,1,2],[4,9,3]]; f=[-11,2,7]; g=[5,-4,9]
seq=list(product(I,repeat=3)); wt={s:prod(L[i][s[i]] for i in I)*prod(K[i][s[i]][s[i+1]] for i in range(2)) for s in seq}; z=sum(wt.values())
def bil(x,M,y):return sum(x[i]*M[i][j]*y[j] for i,j in product(I,repeat=2))
def mm(A,B):return [[sum(A[i][k]*B[k][j] for k in I) for j in I] for i in I]
def center(x):return [a-F(sum(x),3) for a in x]
@lru_cache(None)
def step(s,x,y):
 b=[[K[s][i][j] for j in y] for i in x]; w=[prod(b[i][v[i]] for i in I) for v in P]; Z=sum(w)
 m=[[F(sum(h for h,v in zip(w,P) if v[i]==j),Z) for j in I] for i in I]
 odds=[]
 for (i,j),(k,l) in product(pair,repeat=2):
  p,q=b[i][k]*b[j][l],b[i][l]*b[j][k];odds.append(F(abs(p-q),p+q))
 return m,min(odds)
@lru_cache(None)
def triple(x,y,o):
 A,oa=step(0,x,y);B,ob=step(1,y,o); T=mm(A,B); S=[[v-F(1,3) for v in row] for row in T];u=sum(v*v for row in S for v in row); v=sum(T[0][p[0]]*T[1][p[1]]*T[2][p[2]]*(-1)**sum(p[a]>p[b] for a,b in pair) for p in P)**2
 # Both squared singular values <1/4 iff their sum<1/2 and char(1/4)>0.
 gate=oa*ob>F(1,2) and u<F(1,2) and F(1,16)-u/4+v>0
 x0=[f[i] for i in x];o2=[g[i] for i in o];return gate,bil(center(x0),T,center(o2))/2,bil(x0,T,[1,0,-1]),bil(x0,mm(B,A),[1,0,-1])
def minor(s,x,y):
 p=K[s][x[s]][x[s+1]]*K[s][y[s]][y[s+1]];q=K[s][x[s]][y[s+1]]*K[s][y[s]][x[s+1]];return F(p-q,p+q)
stat={}; frac={}; raw=routed=tworouted=F(0); zgate=0
for a,b,c in product(seq,repeat=3):
 x,y,o=zip(a,b,c);key=(tuple(sorted(x)),tuple(sorted(y)),o);W,rc,fc,wc=triple(*key); w=wt[a]*wt[b]*wt[c];row=stat.setdefault(key,[0,0,0]);row[0]+=w*(f[a[0]]-f[c[0]]);row[1]+=w
 if not W:continue
 zgate+=w;frac[a,b]=frac.get((a,b),0)+wt[c];raw+=F(w*(f[a[0]]-f[b[0]])*(g[a[2]]-g[b[2]]),2);routed+=w*rc
for (a,b),n in frac.items():
 t=minor(0,a,b)*minor(1,a,b);assert abs(t)>F(1,2) and 0<n<z
 tworouted+=F(wt[a]*wt[b]*n*(f[a[0]]-f[b[0]])*(g[a[2]]-g[b[2]]),2)*t
assert 0<zgate<z**3 and raw==routed==tworouted and raw!=0
assert all(row[0]==row[1]*triple(*key)[2] for key,row in stat.items());assert any(row[0]!=row[1]*triple(*key)[3] for key,row in stat.items())
print('PASS',len(seq)**3,'triples;',len(stat),'fixed-exterior orbit identities;',len(frac),'proper fractional slices; nonzero signed gate agrees by three routes, reversed product fails; manufactured chain only')
# Independent §4 via 3x4->4x4->4x3 minors, unequal conditional normalizers.
sg=lambda p:(-1)**sum(p[a]>p[b] for a,b in pair)
def det(B):return sum(sg(p)*prod(B[i][p[i]] for i in I) for p in P)
def perm(B):return sum(prod(B[i][p[i]] for i in I) for p in P)
J=range(4); strata=list(combinations(J,3)); H=[[1]*4,[2,1,4,5],[F(1,x) for x in [2,1,4,5]]]; A=[[3,6,2,1],[4,2,3,7],[6,3,9,1],[2,4,7,8]];B=[[4,2,3],[3,7,8],[6,1,3],[7,4,2]]; L=[2,3,4,7];R=[5,9,1,4]
def sl(M,x,y):return [[M[i][j] for j in y] for i in x]
num=[[sum(H[k][i]*L[i]*A[i][j]*R[j]*B[j][e] for i,j in product(J,repeat=2)) for e in I] for k in I]; Z=num[0]; D=[[F(num[k][e],Z[e]) for e in I] for k in I]; v=F(0)
for x,y in product(strata,repeat=2):
 c,d=sl(A,x,y),sl(B,y,I);mass=prod(L[i] for i in x)*prod(R[j] for j in y)*perm(c)*perm(d);v+=mass*det(sl(H,I,x))*F(det(c),perm(c))*F(det(d),perm(d))
assert v==det(D)*prod(Z)!=0
cy=[[2,2,1],[1,2,2],[2,1,2]];w=[prod(cy[i][p[i]] for i in I) for p in P]; M=[[F(sum(v for v,p in zip(w,P) if p[i]==j),sum(w)) for j in I] for i in I]; char=F(det(cy),perm(cy));assert char!=det(M) and prod(v for p,v in zip(P,w) if sg(p)==1)==prod(v for p,v in zip(P,w) if sg(p)==-1)
print('PASS finite normalized opposed tilts by 16 distinct ordered-stratum choices, multiple competing triples; attainable cyclic character',char,'vs centered determinant',det(M))

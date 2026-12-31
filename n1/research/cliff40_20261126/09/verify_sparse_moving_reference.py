#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product

N=3
def wt(s): return 2**len(s)
def hm(mat):
    return max(max(sum(a*wt(Y) for j,l in enumerate(row) for a,Y in l) for row in mat),
               max(sum(a*wt(Y) for i in range(N) for a,Y in mat[i][j]) for j in range(N)))
def bm(mat):
    return max(sum(a*wt(Y) for row in mat for labels in row for a,Y in labels if x in Y) for x in range(N))
def hv(vec): return max(sum(a*wt(Y) for a,Y in l) for l in vec)
def bv(vec): return max(sum(a*wt(Y) for labels in vec for a,Y in labels if x in Y) for x in range(N))
def matmul(X,Y):
    return [[[(a*b,S|T) for k in range(N) for a,S in X[i][k] for b,T in Y[k][j]] for j in range(N)] for i in range(N)]
chain=0
for scale in [F(1,100),F(1,40),F(1,20)]:
    Q=[[[(scale,frozenset((i,j)))] if j in (i,(i+1)%N) else [] for j in range(N)] for i in range(N)]
    h,b=hm(Q),bm(Q)
    X=Q
    for length in range(1,7):
        assert hm(X)<=h**length
        assert bm(X)<=length*b*h**(length-1)
        chain+=1
        X=matmul(X,Q)

trees=0
# Fixed local forcing and a single binary Taylor tensor per gradient row.
# Build actual unmerged labelled tree unions for finite Picard heights.
for f,nc in product([F(1,100),F(1,200)], [F(1,10),F(1,20)]):
    A=[[[(F(1,10),frozenset((i,j)))] if j in (i,(i+1)%N) else [] for j in range(N)] for i in range(N)]
    HA,BA=hm(A),bm(A)
    b0=[[(f,frozenset((i,)))] for i in range(N)]
    h0,b00=hv(b0),bv(b0)
    # tensor i has ordered children i and next(i)
    np=nc*4; cp=np; dp=max(sum(nc*4 for i in range(N) if x in (i,(i+1)%N)) for x in range(N))
    u=2*HA*h0
    assert HA*np*u*u<=u/2
    k=HA*2*cp*u
    assert k<=F(1,2)
    D=BA*(h0+np*u*u)+HA*(b00+dp*u*u)
    a=[[] for _ in range(N)]
    for height in range(1,4):
        v=[b0[i]+[(nc*c*d,Y|Z|frozenset((i,(i+1)%N))) for c,Y in a[i] for d,Z in a[(i+1)%N]] for i in range(N)]
        a=[[(c*d,Y|Z) for j in range(N) for c,Y in A[i][j] for d,Z in v[j]] for i in range(N)]
        assert hv(a)<=u and bv(a)<=D/(1-k)
        trees+=sum(len(l) for l in a)
cycles=0
for aa,bb,cc in product([F(1,10),F(1,5)],[F(1,7),F(1,9)],[F(1,8),F(1,12)]):
    B=[[[(aa,frozenset((x,i)))] if i in (x,(x+1)%N) else [] for i in range(N)] for x in range(N)]
    S=[[[(bb,frozenset((x,z)))] for z in range(N)] for x in range(N)]
    K=[[[(cc,frozenset((i,j)))] for j in range(N)] for i in range(N)]
    HB,HS,HK=hm(B),hm(S),hm(K)
    BB,BS,BK=bm(B),bm(S),bm(K)
    terms=[(a*b*c*d,U|V|W|Z) for x,z,i,j in product(range(N),repeat=4)
           for a,U in B[x][i] for b,V in S[x][z] for c,W in B[z][j] for d,Z in K[i][j]]
    price=max(sum(a*wt(Y) for a,Y in terms if r in Y) for r in range(N))
    assert price<=2*BB*HB*HS*HK+BS*HB**2*HK+BK*HB**2*HS
    cycles+=len(terms)
print(f'PASS {chain} grouped-chain support budgets; {trees} explicit sparse Picard-tree labels; {cycles} four-factor cycle labels')

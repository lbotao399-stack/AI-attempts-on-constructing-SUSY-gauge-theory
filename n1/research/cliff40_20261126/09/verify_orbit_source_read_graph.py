#!/usr/bin/env python3
"""Exact rational finite analogues of local orbit graph and full-read row prices.
Finite determinant-positive sign rotations are only algebra controls, not full SU(2) Haar."""
from itertools import combinations, product
from fractions import Fraction as Q
from random import Random

r=Random(14309)
def subsets(s):
    s=tuple(s)
    for n in range(len(s)+1):yield from map(frozenset,combinations(s,n))
def comps(D,S):
    remain=set(D); out=[]
    while remain:
        C={remain.pop()}
        while True:
            add={i for i in remain if any(S[i]&S[j] for j in C)}
            if not add:break
            C|=add;remain-=add
        out.append(frozenset(C))
    return out

def compatible(D,conf):return not any(frozenset({i,j}) in conf for i,j in combinations(D,2))
def prod(xs):
    z=Q(1)
    for x in xs:z*=x
    return z
# Four diagonal determinant-positive rotations, x,y independent; roots fixed.
rot=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
parent={0:0,1:0,2:1,3:2,4:3}
roots=(0,); internal=(1,2,3,4)
ident=(1,1,1)

# Even polynomial in independent scalar source/score coefficients is realized by
# coefficientwise squarefree factors with up to two tags.
def padd(x,y):
    z=x.copy()
    for k,v in y.items():z[k]=z.get(k,Q(0))+v
    return {k:v for k,v in z.items() if v}
def pmul(x,y):
    z={}
    for k,a in x.items():
        for l,b in y.items():
            if not k&l:
                n=k|l;z[n]=z.get(n,Q(0))+a*b
    return {k:v for k,v in z.items() if v}
def pprod(xs):
    z={0:Q(1)}
    for x in xs:z=pmul(z,x)
    return z

def avg(V,labels,reads,functions):
    S=sorted(set().union(*(reads[i] for i in labels))); z={}
    for hvals in product(rot,repeat=len(S)):
        h={0:ident}|dict(zip(S,hvals))
        z=padd(z,pprod(functions[i](h) for i in labels))
    n=4**len(S)
    return {k:v/n for k,v in z.items() if v}

# Actual orbit of arbitrary real matrix entry U^h_ij = h_a[i] U_ij h_b[j].
# Non-equivariant spectator 1+F and gauge-dependent source action F' formed directly.
count=norm_checks=0
for t in range(100):
    n=5; edges=[tuple(r.sample(range(5),2)) for _ in range(n)]
    cols=[(r.randrange(3),r.randrange(3)) for _ in range(n)]
    vals=[Q(r.randint(-5,5),7) for _ in range(n)]
    reads=[frozenset(e)-{0} for e in edges]; Y=[frozenset(parent[a] for a in e) for e in edges]
    def makefun(e,c,v,i):
        a,b=e;j,k=c
        def f(h):
            u=v*h[a][j]*h[b][k]
            return {0:Q(1,2)+u, 1<<(i%2):u*u+u}
        return f
    funcs=[makefun(e,c,v,i) for i,(e,c,v) in enumerate(zip(edges,cols,vals))]
    conf={frozenset(ij) for ij in combinations(range(n),2) if r.randrange(4)==0}
    for D in subsets(range(n)):
        if not compatible(D,conf):continue
        full=avg(None,D,reads,funcs)
        C=comps(D,reads)
        fact=pprod(avg(None,c,reads,funcs) for c in C)
        assert full==fact
        count+=1
        for i,j in combinations(D,2):
            if not Y[i]&Y[j]:assert not reads[i]&reads[j]
    # arbitrary unequal actual radii for two individual coefficients; orbit-sup BEFORE sum
    for i in range(n):
        arr=[];ss=sorted(reads[i]);
        for hvals in product(rot,repeat=len(ss)):
            arr.append(funcs[i]({0:ident}|dict(zip(ss,hvals))))
        keys={k for p in arr for k in p};weights={k:Q(r.randint(1,5),3) for k in keys}
        A=avg(None,[i],reads,funcs)
        assert sum(weights[k]*abs(A.get(k,0)) for k in keys)<=sum(weights[k]*max(abs(p.get(k,0)) for p in arr) for k in keys)
        norm_checks+=1
# Common-orbit negative: one mean vanishes, two sharing same h do not.
S=[{1},{1}]; f=[lambda h:{1:Q(h[1][0])},lambda h:{2:Q(h[1][0])}]
assert avg(None,[0],S,f)=={} and avg(None,[1],S,f)=={}
assert avg(None,[0,1],S,f)=={3:Q(1)}

# Actual cover costs replaced by integer multiplicative support price a(Y)=2^|Y|,
# submultiplicative under union; direct root price uses full sets.
def wt(s):return 2**len(s)
rows=hits=contacts=0
for t in range(300):
    v=4;n=3
    K={}; KS={};F={};FS={};G={};GS={}
    for i,j in product(range(n),repeat=2):
        KS[i,j]=frozenset({i,j}|set(r.sample(range(v),r.randrange(3))))
        K[i,j]=Q(r.randrange(6),7)*wt(KS[i,j])
    for i,a in product(range(n),repeat=2):
        FS[i,a]=frozenset({i}|set(r.sample(range(v),r.randrange(3))))
        GS[i,a]=frozenset({i}|set(r.sample(range(v),r.randrange(3))))
        # actual per-tag radii, not shrunk
        F[i,a]=Q(r.randrange(6),8)*Q(a+1,3)*wt(FS[i,a])
        G[i,a]=Q(r.randrange(6),9)*Q(2*a+1,3)*wt(GS[i,a])
    AK=max(sum(K[i,j] for j in range(n)) for i in range(n));CK=max(sum(K[i,j] for i in range(n)) for j in range(n))
    AF=max(sum(F[i,a] for a in range(n)) for i in range(n));AG=max(sum(G[j,b] for b in range(n)) for j in range(n))
    for i in range(n):
        assert sum(K[i,j]*F[j,a] for j,a in product(range(n),repeat=2))<=AK*AF;rows+=1
    for x in range(v):
        BK=sum(k for ij,k in K.items() if x in KS[ij]);BF=sum(f for ia,f in F.items() if x in FS[ia]);BG=sum(g for jb,g in G.items() if x in GS[jb]);
        # weighted whole product is ≤ product of preweighted factors by support submultiplicativity
        shift=sum(K[i,j]*F[j,a] for i,j,a in product(range(n),repeat=3) if x in KS[i,j]|FS[j,a])
        assert shift<=BK*AF+CK*BF;hits+=1
        c=sum(F[i,a]*K[i,j]*G[j,b] for i,j,a,b in product(range(n),repeat=4) if x in FS[i,a]|KS[i,j]|GS[j,b])
        assert c<=AF*AG*BK+BF*AK*AG+AF*CK*BG;contacts+=1
# A source-leg root needs column price, not just row price.
K=[[1,0,0],[1,0,0],[1,0,0]]; F=[1,0,0]
assert max(map(sum,K))==1 and sum(K[i][0]*F[0] for i in range(3))==3
print(f'PASS exact {count} joint compatible-source orbit factorizations, {norm_checks} unequal-radius orbit coefficient sup controls, {rows} shift rows, {hits} union hits, {contacts} complete two-leg contacts; common-orbit and column/row negative controls.')
# Exact stripping for full endpoint boxes, preserving original arbitrary F(U^h).
def matmul(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return list(map(list,zip(*A)))
def diag(v):return [[v[i] if i==j else 0 for j in range(len(v))] for i in range(len(v))]
def mm(*xs):
    z=xs[0]
    for a in xs[1:]:z=matmul(z,a)
    return z

def mat(rows,cols):return [[Q(r.randint(-4,4),7) for _ in range(cols)] for _ in range(rows)]
strip=0
for t in range(200):
    n=9; Rh=diag(ident+r.choice(rot)+r.choice(rot)); P=diag((1,1,1,0,0,0,1,1,1)); R=diag((0,0,0,1,1,1,1,1,1))
    G=mat(n,n); K=mm(P,G,R,G,P); Gh=mm(Rh,G,Rh); Kh=mm(P,Gh,R,Gh,P)
    assert Kh==mm(Rh,K,Rh)
    Qrow=mat(2,n); Qh=mm(Qrow,Rh); Fh=mat(3,n); Ftilde=mm(Fh,Rh)
    assert mm(Fh,Kh,tr(Qh))==mm(Ftilde,K,tr(Qrow))
    assert mm(Fh,Kh,tr(Fh))==mm(Ftilde,K,tr(Ftilde))
    assert mm(Qh,Kh,tr(Qh))==mm(Qrow,K,tr(Qrow))
    strip+=1
print(f'PASS {strip} exact grouped endpoint projector covariance and F̃/contact stripping controls, arbitrary rows.')

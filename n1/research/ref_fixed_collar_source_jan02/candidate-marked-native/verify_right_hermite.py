"""Independent exact right-Grassmann Hermite detector check."""
from fractions import Fraction as F
from itertools import combinations
import random
rng=random.Random(771)
def add(A,B):
    C=A.copy()
    for k,v in B.items():C[k]=C.get(k,F(0))+v
    return {k:v for k,v in C.items() if v}
def scale(c,A):return {k:c*v for k,v in A.items() if c*v}
def mul(A,B):
    C={}
    for a,u in A.items():
        for b,v in B.items():
            if set(a)&set(b):continue
            c=tuple(sorted(a+b));sgn=(-1)**sum(i>j for i in a for j in b)
            C[c]=C.get(c,F(0))+sgn*u*v
    return {k:v for k,v in C.items() if v}
def right(p,A):
    C={}
    for a,u in A.items():
        if p not in a:continue
        j=a.index(p);b=a[:j]+a[j+1:]
        C[b]=C.get(b,F(0))+(-1)**(len(a)-1-j)*u
    return {k:v for k,v in C.items() if v}
checks=0
for n in [4,6,8]:
    for case in range(4):
        M=[[F(0) for j in range(n)] for i in range(n)]
        for i,j in combinations(range(n),2):M[i][j]=F(rng.randrange(-4,5),rng.randrange(1,4));M[j][i]=-M[i][j]
        form={(i,j):M[i][j] for i,j in combinations(range(n),2) if M[i][j]}
        G={():F(1)};powG=G.copy()
        for k in range(1,n//2+1):
            powG=scale(F(1,k),mul(powG,form));G=add(G,powG)
        L=lambda A:mul(G,A).get(tuple(range(n)),F(0))
        if not L({():F(1)}):continue
        eta=[right(p,form) for p in range(n)]
        X={w:F(rng.randrange(-4,5)) for w in combinations(range(n),3)}
        for p,q,r in combinations(range(n),3):
            c=lambda p,q:M[q][p]
            W=add(add(mul(mul(eta[p],eta[q]),eta[r]),scale(c(q,r),eta[p])),add(scale(-c(p,r),eta[q]),scale(c(p,q),eta[r])))
            assert L(mul(X,W))==X.get((p,q,r),0)*L({():F(1)});checks+=1
            assert L(mul(scale(-1,W),X))==L(mul(X,W));checks+=1
print(f'PASS {checks} exact right-Grassmann cubic detector and insertion order identities.')

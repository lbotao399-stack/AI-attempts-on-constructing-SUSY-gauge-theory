"""Exact determinant-square, alternating outer response and covariance minor fixtures."""
from fractions import Fraction as F
from itertools import permutations,product
from random import Random
r=Random(152293)
def det(A):
    n=len(A); v=F(0)
    for p in permutations(range(n)):
        s=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        t=F(s)
        for i,j in enumerate(p): t*=A[i][j]
        v+=t
    return v
def perm(A):
    n=len(A);v=F(0)
    for p in permutations(range(n)):
        t=F(1)
        for i,j in enumerate(p): t*=A[i][j]
        v+=t
    return v
count=0
for _ in range(8):
    B=[[F(r.randrange(1,8)) for _ in range(3)] for __ in range(3)]
    g=[F(r.randrange(1,5)) for _ in range(3)]
    f=[F(r.randrange(-6,7)) for _ in range(3)]
    h=[F(r.randrange(-6,7)) for _ in range(3)]
    # Actual normalized single seam product, three possible exterior states.
    p={(x,y):g[x]*B[x][y] for x,y in product(range(3),repeat=2)}
    tot=sum(p.values());p={u:q/tot for u,q in p.items()}
    py=[sum(p[x,y] for x in range(3)) for y in range(3)]
    mf=[sum(p[x,y]*f[x] for x in range(3))/py[y] for y in range(3)]
    mh=[sum(p[x,y]*h[x] for x in range(3))/py[y] for y in range(3)]
    ef=sum(a*b for a,b in zip(py,mf));eh=sum(a*b for a,b in zip(py,mh))
    vf=sum(py[y]*(mf[y]-ef)**2 for y in range(3));vh=sum(py[y]*(mh[y]-eh)**2 for y in range(3))
    co=sum(py[y]*(mf[y]-ef)*(mh[y]-eh) for y in range(3))
    lhs=F(0);rhs=F(0)
    for Y in product(range(3),repeat=3):
        ay=det([[F(1)]*3,[mf[y] for y in Y],[mh[y] for y in Y]])
        w=py[Y[0]]*py[Y[1]]*py[Y[2]]
        lhs+=w*ay*ay
        for X in product(range(3),repeat=3):
            ax=det([[F(1)]*3,[f[x] for x in X],[h[x] for x in X]])
            M=[[B[x][y] for y in Y] for x in X]
            t=det(M)/perm(M)
            rhs+=ay*ax*t*p[X[0],Y[0]]*p[X[1],Y[1]]*p[X[2],Y[2]]
            count+=1
    assert lhs==rhs==6*(vf*vh-co*co)
# Generic finite PSD covariance Gram matrices
for _ in range(25):
    cols=[[F(r.randrange(-3,4)) for _ in range(5)] for __ in range(4)]
    C=[[sum(a*b for a,b in zip(x,y)) for y in cols] for x in cols]
    E2=sum(C[i][i]*C[j][j]-C[i][j]**2 for i in range(4) for j in range(i+1,4))
    assert E2==(sum(C[i][i] for i in range(4))**2-sum(C[i][j]*C[j][i] for i in range(4) for j in range(4)))/2
print(f"PASS {count} exact baseline 3-copy determinant-square terms and 25 PSD covariance minor fixtures.")

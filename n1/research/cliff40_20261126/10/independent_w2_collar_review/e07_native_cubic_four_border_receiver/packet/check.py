from itertools import combinations
from fractions import Fraction as F
from math import prod
from random import Random
def pf(A):
    if not A:return 1
    return sum((-1)**(j+1)*A[0][j]*pf([[A[k][l] for l in range(len(A)) if l not in (0,j)] for k in range(len(A)) if k not in (0,j)]) for j in range(1,len(A)))
def det(A):
    if not A:return 1
    return sum((-1)**j*A[0][j]*det([r[:j]+r[j+1:] for r in A[1:]]) for j in range(len(A)))
def skew(n,r):
    A=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        A[i][j]=r.randrange(-3,4);A[j][i]=-A[i][j]
    return A
def border(A,cols):
    N=len(A);m=len(cols)
    return [list(A[i])+[b[i] for b in cols] for i in range(N)]+[[-v for v in b]+[0]*m for b in cols]
def ext(A,cols):
    N=len(A); m=len(cols)
    sign=(-1)**(m*(m-1)//2+m//2)
    # Coefficient under exp(-lambda^T A lambda/2); parent dimension N/2 even.
    assert sign==1
    return sum((-1)**(sum(I)-m*(m-1)//2)*det([[b[i] for b in cols] for i in I])
       *(-1)**((N-m)//2)*pf([[A[i][j] for j in range(N) if j not in I] for i in range(N) if i not in I]) for I in combinations(range(N),m))
R=Random(18)
for k in range(130):
    n=4 if k%3 else 8
    A=skew(n,R)
    if k%4==0:
        for i in range(4):
            for j in range(n):A[i][j]=A[j][i]=0
    v,x,y,L=[[R.randrange(-3,4) for i in range(n)] for j in range(4)]
    value=pf(border(A,[v,x,y,L]))
    assert value==ext(A,[v,x,y,L])
    H=[[a*b-c*d for b,c in zip(y,x)] for a,d in zip(x,y)]
    plus=[[A[i][j]+H[i][j] for j in range(n)] for i in range(n)]
    minus=[[A[i][j]-H[i][j] for j in range(n)] for i in range(n)]
    assert value==-F(pf(border(plus,[v,L]))-pf(border(minus,[v,L])),2)
print("PASS 130 ordered borders, complementary minors and singular-safe rank-two derivative controls")

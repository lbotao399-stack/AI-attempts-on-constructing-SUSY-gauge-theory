from fractions import Fraction
from itertools import product
from random import Random
# exact Gaussian integer arithmetic via Python complex is exact here for small integer components
r=Random(20270102)
def mul(A,B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B)))for j in range(len(B[0]))]for i in range(len(A))]
def T(A,c=False):
    return [[A[i][j].conjugate() if c else A[i][j] for i in range(len(A))] for j in range(len(A[0]))]
def conj(A):return [[x.conjugate() for x in row] for row in A]
def rand(n,m):return [[complex(r.randrange(-2,3),r.randrange(-2,3))for j in range(m)]for i in range(n)]
checks=0
different=0
for _ in range(100):
    K=rand(4,4);K=[[K[i][j]-K[j][i]for j in range(4)]for i in range(4)]
    A=[rand(4,3) for _ in range(2)];B=[rand(4,3) for _ in range(2)]
    for tag in range(2):
        W=A if tag else B
        terms=[mul(mul(T(X,tag),K),conj(Y) if tag else Y) for X,Y in product(W,repeat=2)]
        P=[[sum(t[i][j]for t in terms)for j in range(3)]for i in range(3)]
        for i,j in product(range(3),repeat=2):
            raw=sum((X[a][i].conjugate() if tag else X[a][i])*K[a][b]*(Y[b][j].conjugate() if tag else Y[b][j]) for X,Y in product(W,repeat=2)for a,b in product(range(4),repeat=2))
            assert raw==P[i][j] and P[i][j]==-P[j][i]
            checks+=1
        mixed=[mul(mul(T(X,True),K),Y) for X,Y in product(A,B)]
        M=[[sum(t[i][j]for t in mixed)for j in range(3)]for i in range(3)]
        different+=P!=M
print('PASS',checks,'rectangular same-tag exact integer coefficient checks;',different,'of 200 unequal mixed matrices')

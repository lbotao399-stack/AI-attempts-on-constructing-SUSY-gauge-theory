from fractions import Fraction as F
from itertools import product

def mm(a,b): return [[sum((a[i][k]*b[k][j] for k in range(len(b))),F(0)) for j in range(len(b[0]))] for i in range(len(a))]
def tr(a):return list(map(list,zip(*a)))
def add(a,b):return [[x+y for x,y in zip(i,j)] for i,j in zip(a,b)]
def sub(a,b):return [[x-y for x,y in zip(i,j)] for i,j in zip(a,b)]
def scale(a,k):return [[x*k for x in r] for r in a]
I=[[F(i==j) for j in range(3)] for i in range(3)]
Rx=[[1,0,0],[0,-1,0],[0,0,-1]]
Ry=[[-1,0,0],[0,1,0],[0,0,-1]]
Rz=[[-1,0,0],[0,-1,0],[0,0,1]]
Sx=[[1,0,0],[0,0,-1],[0,1,0]]
Sz=[[0,-1,0],[1,0,0],[0,0,1]]
n=0;commuting=0
for entries in product(range(-1,2),repeat=9):
    A=[list(map(F,entries[3*i:3*i+3])) for i in range(3)]
    if all(mm(A,R)==mm(R,A) for R in (Rx,Ry,Rz,Sx,Sz)):
        assert A==scale(I,A[0][0])
        commuting+=1
    n+=1
m=0
for c,P,R,S in product(range(-3,4),(I,Rx,Ry,Rz,Sx,Sz),(I,Rx,Ry,Sx),(I,Rz,Sz)):
    C0=scale(P,c)
    assert scale(mm(mm(R,P),tr(S)),c)==mm(mm(R,C0),tr(S))
    assert tr(C0)==scale(tr(P),c)
    m+=1
def M(seed):return [[F((seed+3*i+5*j+3*i*j)%13-6,3) for j in range(3)] for i in range(3)]
s=0
for i,j,k in product(range(10),range(5),range(4)):
    U,V,C,D=M(i),M(j+10),M(k+20),M(i+j+k+30)
    X=sub(mm(mm(U,C),tr(U)),mm(mm(V,D),tr(V)))
    Y=add(add(mm(mm(sub(U,V),C),tr(U)),mm(mm(V,sub(C,D)),tr(U))),mm(mm(V,D),tr(sub(U,V))))
    assert X==Y
    s+=1
print(f"PASS {n} color block controls ({commuting} scalar commutants), {m} transporter covariance cases, {s} ordered three-term splits")

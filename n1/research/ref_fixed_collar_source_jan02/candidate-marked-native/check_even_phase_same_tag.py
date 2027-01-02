#!/usr/bin/env python3
"""Independent exact signed phase and same-tag coefficient checks.
This is not a Lean replay and not an integrated owner/transfer check.
"""
from itertools import combinations, product
from fractions import Fraction as F

# Native phase in doubled-tag order: true -> i, false -> -i.
# Use integer exponents modulo four, avoiding floating point.
tags = [(b,j) for b in (False,True) for j in range(6)]
for mask in range(1<<len(tags)):
    K=[tags[j] for j in range(len(tags)) if mask>>j&1]
    signed=sum(1 if b else -1 for b,_ in K)
    exponent=signed%4
    if len(K)%2==0:
        assert exponent in (0,2)
        w=1 if exponent==0 else -1
        for z in (F(-3,7),F(0),F(5,11)):
            p=(1+w)*z/2
            q=(1-w)*z/2
            assert p+q==z and abs(p)+abs(q)==abs(z)
assert sum(1 if b else -1 for b in (True,False))%4==0
assert sum(1 if b else -1 for b in (True,True))%4==2
assert sum(1 if b else -1 for b in (False,False))%4==2

def ordered_pair(p,q):
    if p==q:
        return None, F(0)
    return tuple(sorted((p,q))),F(1 if p<q else -1)

def quad(K,b):
    N=len(K); A={}
    for i,j in product(range(N),repeat=2):
        S,sign=ordered_pair((b,i),(b,j))
        if sign:
            A[S]=A.get(S,F(0))+F(K[i][j])*sign/2
    return A

def read(A,i,j):
    S,sign=ordered_pair(i,j)
    return sign*A.get(S,F(0))

count=0
for N in range(1,8):
    # All exact matrix units, including diagonal collision, and both tags.
    for k,l in product(range(N),repeat=2):
        K=[[F(int((i,j)==(k,l)),3) for j in range(N)] for i in range(N)]
        for b in (False,True):
            A=quad(K,b)
            for i,j in product(range(N),repeat=2):
                assert read(A,(b,i),(b,j))==(K[i][j]-K[j][i])/2
                assert read(A,(not b,i),(b,j))==0
                count+=1
    # Every unordered distinct pair appears in exactly two orders.
    for p,q in combinations(range(N),2):
        S,_=ordered_pair(p,q)
        assert sum(ordered_pair(i,j)[0]==S for i,j in product(range(N),repeat=2))==2
print("PASS: 4096 phase masks; %d exact same-tag matrix-unit row tests; collision/ordering incidence verified" % count)
# Actual native openTrue/openFalse Gaussian-integer matrices.
from random import Random
rng=Random(20270102)
Z=(0,0)
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[0],-a[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return (a[0],-a[1])
def sm(A,B):
    return [[sumGI(mul(A[i][k],B[k][j]) for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]
def sumGI(xs):
    s=Z
    for x in xs:s=plus(s,x)
    return s
def trans(A):return [list(row) for row in zip(*A)]
def bar(A):return [[conj(x) for x in row] for row in A]
def randomGI():return (rng.randrange(-3,4),rng.randrange(-3,4))
for _ in range(100):
    nf=rng.randrange(2,7);nc=rng.randrange(2,5)
    U=[[randomGI() for j in range(nc)] for i in range(nf)]
    V=[[randomGI() for j in range(nc)] for i in range(nf)]
    K=[[Z for _ in range(nf)] for _ in range(nf)]
    for i,j in combinations(range(nf),2):
        K[i][j]=randomGI()
        K[j][i]=neg(K[i][j])
    A=sm(sm(trans(bar(U)),K),bar(U))
    B=sm(sm(trans(V),K),V)
    for X,R in ((A,bar(U)),(B,V)):
        for i,j in product(range(nc),repeat=2):
            assert X[i][j]==sumGI(mul(mul(R[p][i],K[p][q]),R[q][j])
                                  for p,q in product(range(nf),repeat=2))
            assert X[j][i]==neg(X[i][j])
print("PASS: 100 exact Gaussian-integer complete-wing substitution and skew recovery diagnostics")
# Exact color-pairing transport checks in the native symmetric-square basis.
one=(1,0);negone=(-1,0);ii=(0,1);mi=(0,-1)
J=[[Z,Z,one],[Z,negone,Z],[one,Z,Z]]
I3=[[one if i==j else Z for j in range(3)] for i in range(3)]
D=[[ii,Z,Z],[Z,one,Z],[Z,Z,mi]]
colors=[I3,J,D,sm(J,D),sm(D,J),sm(D,D)]
dag=lambda A:trans(bar(A))
for A in colors:
    assert sm(sm(A,J),trans(A))==J
    assert sm(dag(A),A)==I3 and sm(A,dag(A))==I3
for _ in range(100):
    G1,G2,H1,H2=[rng.choice(colors) for _ in range(4)]
    A=[[randomGI() for j in range(3)] for i in range(3)]
    B=[[randomGI() for j in range(3)] for i in range(3)]
    K=[[randomGI() for j in range(3)] for i in range(3)]
    KT=sm(sm(G1,K),trans(G2))
    KF=sm(sm(bar(G1),K),dag(G2))
    assert sm(KT,J)==sm(sm(G1,sm(K,J)),dag(G2))
    assert sm(J,KF)==sm(sm(G1,sm(J,K)),dag(G2))
    AA=sm(sm(G1,A),dag(H1));BB=sm(sm(G2,B),dag(H2))
    Ltrue=sm(sm(dag(A),K),bar(B)); Lfalse=sm(sm(trans(A),K),B)
    assert sm(sm(dag(AA),KT),bar(BB))==sm(sm(H1,Ltrue),trans(H2))
    assert sm(sm(trans(AA),KF),BB)==sm(sm(bar(H1),Lfalse),dag(H2))
print("PASS: 100 exact native color-pairing congruence and same-tag supported wing gauge diagnostics")

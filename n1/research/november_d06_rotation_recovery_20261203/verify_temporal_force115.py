#!/usr/bin/env python3
"""Exact finite native temporal coherent color-cut algebra. No physical gap claim."""
from fractions import Fraction as Q
from itertools import permutations, product

N=6; dim=1<<N
basis=[tuple(i for i in range(N) if n>>i&1) for n in range(dim)]

def sgn(seq): return (-1)**sum(a>b for i,a in enumerate(seq) for b in seq[i+1:])
def zeros(n): return [[0]*n for _ in range(n)]
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def madd(A,B): return [[a+b for a,b in zip(row,other)] for row,other in zip(A,B)]
def smul(c,A): return [[c*a for a in row] for row in A]
def msub(A,B): return madd(A,smul(-1,B))
def mm(A,B):
    n=len(A); C=zeros(n)
    for i in range(n):
        for j,a in enumerate(A[i]):
            if a:
                for k,b in enumerate(B[j]):
                    if b: C[i][k]+=a*b
    return C

def transpose(A): return [list(row) for row in zip(*A)]
def nonzero(A): return any(a for row in A for a in row)

def dgamma(A):
    n=len(A); D=zeros(dim)
    for col,occ in enumerate(basis):
        for slot,j in enumerate(occ):
            for i in range(n):
                a=A[i][j]
                if not a or (i!=j and i in occ): continue
                out=list(occ); out[slot]=i
                row=sum(1<<k for k in out)
                D[row][col]+=a*sgn(out)
    return D

L3=[[[0,0,0],[0,0,-1],[0,1,0]],
    [[0,0,1],[0,0,0],[-1,0,0]],
    [[0,-1,0],[1,0,0],[0,0,0]]]
L=[[[M[i%3][j%3] if i//3==j//3 else 0 for j in range(N)] for i in range(N)] for M in L3]
L2=[mm(A,A) for A in L]
Lsum=zero6=zeros(N)
for A in L2: Lsum=madd(Lsum,A)
assert Lsum==smul(-2,eye(N))
occ=dgamma(eye(N))
F=[dgamma(A) for A in L]; Fs=[mm(A,A) for A in F]
for A in F: assert transpose(A)==smul(-1,A)
C=zeros(dim)
for A in Fs: C=msub(C,A)
assert C==transpose(C)
for A in F+[occ]: assert mm(A,C)==mm(C,A)
# Exact polynomial annihilation certifies eigenvalues in {0,2,6} since C is symmetric.
assert not nonzero(mm(mm(C,msub(C,smul(2,eye(dim)))),msub(C,smul(6,eye(dim)))))

# Independent determinant-minor coefficient calculation: actual Γ(I-sL) on all occupations.
# Do NOT call dgamma in this implementation.
perms=[[(p,sgn(p)) for p in permutations(range(k))] for k in range(N+1)]

def det_jet(A,rows,cols):
    if len(rows)!=len(cols): return (0,0,0)
    num=[0,0,0]
    for p,sign in perms[len(rows)]:
        c0,c1,c2=sign,0,0
        for l,j in enumerate(cols):
            i=rows[p[l]]; a=int(i==j); b=-A[i][j]
            c0,c1,c2=c0*a,c1*a+c0*b,c2*a+c1*b
            if not (c0 or c1 or c2): break
        num[0]+=c0; num[1]+=c1; num[2]+=c2
    return tuple(num)

jets=0; omission=0; rawsum=zeros(dim)
for A,D,Sq,AA in zip(L,F,Fs,L2):
    J=msub(Sq,dgamma(AA))
    for i,j in product(range(dim),repeat=2):
        d0,d1,c2=det_jet(A,basis[i],basis[j])
        assert d0==int(i==j) and d1==-D[i][j] and 2*c2==J[i][j]
        omission += 2*c2!=Sq[i][j]
        jets+=1
    rawsum=madd(rawsum,J)
assert rawsum==msub(smul(2,occ),C)
assert not nonzero(madd(madd(smul(-2,occ),rawsum),C))
assert omission>0
# A real symmetric traceless color tensor occupying one slot of each spin block
# is spin 2, so its actual color-contracted quartic jet has eigenvalue -2.
v=[0]*dim;v[(1<<0)+(1<<3)]=1;v[(1<<1)+(1<<4)]=-1
cv=[sum(a*b for a,b in zip(row,v)) for row in C]
qv=[sum(a*b for a,b in zip(row,v)) for row in rawsum]
assert cv==[6*a for a in v] and qv==[-2*a for a in v]

# Actual disjoint-slot coherent block multiplication with independent affine
# second derivatives in two separate color triplets. Exact coefficient s²t²
# a direct minor expansion, checked against the product of the two raw jets.
A=[[L3[0][i][j] if i<3 and j<3 else 0 for j in range(N)] for i in range(N)]
B=[[L3[1][i-3][j-3] if i>=3 and j>=3 else 0 for j in range(N)] for i in range(N)]
DA,DB=dgamma(A),dgamma(B)
JA=msub(mm(DA,DA),dgamma(mm(A,A))); JB=msub(mm(DB,DB),dgamma(mm(B,B)))
AB=mm(JA,JB)
assert AB==mm(JB,JA)

def det_bijet(A,B,rows,cols):
    if len(rows)!=len(cols): return 0
    out=0
    for p,sign in perms[len(rows)]:
        C={(0,0):sign}
        for l,j in enumerate(cols):
            i=rows[p[l]]; nxt={}
            for (a,b),v in C.items():
                for da,db,c in ((0,0,int(i==j)),(1,0,-A[i][j]),(0,1,-B[i][j])):
                    if c and a+da<=2 and b+db<=2:
                        key=(a+da,b+db);nxt[key]=nxt.get(key,0)+v*c
            C={k:v for k,v in nxt.items() if v}
            if not C: break
        out+=C.get((2,2),0)
    return out
mixed=0
for i,j in product(range(dim),repeat=2):
    assert 4*det_bijet(A,B,basis[i],basis[j])==AB[i][j]
    mixed+=1

# Finite profile bound for a fixed overlap displacement on periodic cuts.
profiles=0
for n in (5,8,11):
    p=[Q((-1)**j*(j+1),n+1) for j in range(n)]
    q=[Q((j*j+1),2*n*n) for j in range(n)]
    pp=sum(a*a for a in p);qq=sum(a*a for a in q)
    for r in range(n):
        pq=sum(p[j]*q[(j+r)%n] for j in range(n))
        assert pq*pq<=pp*qq
        profiles+=1
print(f'PASS: {jets} all-occupation determinant-minor jets, {omission} omitted repeated-slot witnesses, color Casimir exact polynomial/invariance and spin-2 negative quartic; {mixed} disjoint double-jet products; {profiles} profile-contact controls.')

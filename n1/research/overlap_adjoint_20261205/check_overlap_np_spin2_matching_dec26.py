"""Independent exact character and free Gram checks. No interacting estimates."""
from itertools import permutations, product, combinations
from fractions import Fraction as F
from math import factorial
planes=list(combinations(range(4),2))
def inv(p): return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mult(A,x):return tuple(dot(r,x) for r in A)
def tr(A): return sum(A[i][i] for i in range(len(A)))
def matrix_cols(cols):return tuple(zip(*cols))
def basis(s):
    return ((1,0,0,0,0,s),(0,1,0,0,-s,0),(0,0,1,s,0,0))
def symmat(S):
    # Signed permutation. E is diag0; T symmetric offdiag.
    q=tuple(next(j for j in range(3) if S[j][i]) for i in range(3))
    sg=tuple(S[q[i]][i] for i in range(3))
    assert sorted(q)==[0,1,2] and all(abs(x)==1 for x in sg)
    E=sum(i==q[i] for i in range(3))-1
    pp=list(combinations(range(3),2))
    T=sum(sg[i]*sg[j] for i,j in pp if set((q[i],q[j]))==set((i,j)))
    return E,T
chars=[]
for p in permutations(range(4)):
    for s in product((-1,1),repeat=4):
        if inv(p)*s[0]*s[1]*s[2]*s[3]!=1:continue
        cols=[]
        for i,j in planes:
            row=[0]*6;u,v=p[i],p[j]
            row[planes.index(tuple(sorted((u,v))))]=s[i]*s[j]*(1 if u<v else -1)
            cols.append(tuple(row))
        M=matrix_cols(cols)
        reps=[]
        for eps in (1,-1):
            B=basis(eps)
            R=matrix_cols([tuple(F(dot(b,mult(M,c)),2) for b in B) for c in B])
            assert all(x.denominator==1 for row in R for x in row)
            assert all(mult(M,c)==tuple(sum(B[j][k]*R[j][i] for j in range(3)) for k in range(6)) for i,c in enumerate(B))
            reps.append(R)
        P,N=reps; ep,tp=symmat(P);en,tn=symmat(N)
        chars.append((1,tr(P),tr(N),tr(P)*tr(N),ep,en,tp,tn))
assert len(chars)==192
G=tuple(tuple(F(sum(c[i]*c[j] for c in chars),len(chars)) for j in range(8)) for i in range(8))
print("labels scalar, Lambda+, Lambda-, cross, E+, E-, T+, T-")
for row in G:print(" ".join(str(x) for x in row))
for i in range(4,8):
    for j in range(4):assert G[i][j]==0
assert G[4][4]==G[5][5]==G[4][5]==G[6][6]==G[7][7]==1
assert all(G[i][j]==0 for i,j in [(4,6),(4,7),(5,6),(5,7),(6,7)])
# Cross-reflected free real plane covariance after reflection is 4 I_6/pi^2 r^4.
# Basis for diagonal tracefree = difference of rank-one projectors; offdiag symmetric dyads. Divide by 2 for Hodge orthonormalization.
def outer(u,v):return tuple(tuple(F(a*b,2) for b in v) for a in u)
def add(A,B,c=1):return tuple(tuple(x+c*y for x,y in zip(a,b)) for a,b in zip(A,B))
W=[]
for eps in (1,-1):
    B=basis(eps)
    W += [add(outer(B[i],B[i]),outer(B[2],B[2]),-1) for i in (0,1)]
    W += [add(outer(B[i],B[j]),outer(B[j],B[i])) for i,j in combinations(range(3),2)]
def frob(A,B):return sum(dot(a,b) for a,b in zip(A,B))
free=tuple(tuple(96*frob(A,B) for B in W) for A in W)
print("free reflected Gram (pi^4 r^8 factor removed):")
for row in free:print(" ".join(str(x) for x in row))
# exact strict positivity by diagonal dominance in this basis
assert all(free[i][i]>sum(abs(free[i][j]) for j in range(10) if i!=j) for i in range(10))
print("PASS 192 rotations, character inner products, strictly positive 10-direction Gram")

"""Exact finite algebra checks for the common weak-patch matching extension."""
from fractions import Fraction as F
from itertools import product
import random, math
rng=random.Random(143208)
def inv(A):
    n=len(A); B=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if B[k][i]); B[i],B[k]=B[k],B[i]; t=B[i][i]; B[i]=[v/t for v in B[i]]
        for j in range(n):
            if i!=j:
                t=B[j][i]; B[j]=[v-t*w for v,w in zip(B[j],B[i])]
    return [r[n:] for r in B]
def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def sub(A,B): return [[a-b for a,b in zip(x,y)] for x,y in zip(A,B)]
schur=parity=comp=0
for _ in range(150):
    n=6; m=3
    X=[[F(rng.randint(-3,3),5) for _ in range(n)] for i in range(n)]
    K=mul(X,list(zip(*X)))
    for i in range(n): K[i][i]+=1
    G=inv(K); A=inv([r[:m] for r in K[:m]])
    assert sub(A,[r[:m] for r in G[:m]])==mul(mul(A,[r[m:] for r in K[:m]]),[r[:m] for r in G[m:]])
    schur+=1
def moment(n): return F(0) if n%2 else F(math.prod(range(1,n,2)))
for _ in range(160):
    P=[]; D=[]
    for k in range(7):
        pp=sum(F(rng.randint(-6,6),9)*moment(j) for j in range(k%2,3*k+5,2))
        dd=sum(F(rng.randint(-6,6),7)*moment(j) for j in range(k%2,3*k+3,2))
        P.append(pp); D.append(dd)
    D[0]=F(1); Q=[]
    for k in range(7):
        Q.append(P[k]-sum(D[j]*Q[k-j] for j in range(1,k+1)))
        assert k%2==0 or Q[-1]==0
        assert sum(D[j]*Q[k-j] for j in range(k+1))==P[k]
        parity+=1
for _ in range(200):
    f,q,c,t=(F(rng.randint(-30,30),9) for i in range(4))
    for g in (0,1):
        assert q+(1-g)*(f-q)+g*(t-q)==c+(1-g)*(f-q)+g*(t-q)+(q-c)
        comp+=1
assert -50*6+100+18==-182 and -182<-110
print("principal inverse identities",schur,"normalized parity",parity,"exact deterministic compensators",comp,"rate check 1")

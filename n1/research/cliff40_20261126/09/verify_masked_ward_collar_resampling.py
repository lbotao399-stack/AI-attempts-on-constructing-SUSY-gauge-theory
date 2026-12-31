"""Finite exact algebra controls, not Monte Carlo or full SU2 proof."""
from fractions import Fraction as F
from itertools import product
import random, math
rng=random.Random(143208)
def avg(weights, vals):
    return sum(w*v for w,v in zip(weights,vals))/sum(weights)
tower=quot=point=seed=schur=parity=0
for _ in range(400):
    weights=[[F(rng.randint(1,12),rng.randint(1,8)) for x in range(4)] for y in range(3)]
    vals=[[F(rng.randint(-20,20),rng.randint(1,9)) for x in range(4)] for y in range(3)]
    gate=[rng.randint(0,1) for _ in range(3)]
    q=F(rng.randint(-6,6),5)
    T=[avg(w,v) for w,v in zip(weights,vals)]
    num=sum(w*v for wy,vy in zip(weights,vals) for w,v in zip(wy,vy)); den=sum(map(sum,weights))
    rhs=q+sum(w*((1-gate[y])*(vals[y][x]-q)+gate[y]*(T[y]-q)) for y in range(3) for x,w in enumerate(weights[y]))/den
    assert rhs==num/den
    tower+=1
    w=weights[0]; f=vals[0]
    rel=[1+F(rng.randint(-10,10),40) for _ in w]
    d=avg(w,[t-1 for t in rel]); a=avg(w,f); n=avg(w,[u*(t-1) for u,t in zip(f,rel)])
    R=max(map(abs,f)); eps=max(abs(t-1) for t in rel)
    r=avg([u*t for u,t in zip(w,rel)],f)
    assert r==a+(n-a*d)/(1+d)
    assert abs(r-a)<=2*R*eps/(1-eps)
    quot+=1
# Symbolic pointing of one tail occurrence in ordered scalar powers.
for ns in range(1,5):
    for n in range(1,6):
        ws=[F(i+1,60) for i in range(ns)]
        for j in range(ns):
            v=sum(math.prod(ws[i] for i in seq)*sum(i==j for i in seq) for seq in product(range(ns),repeat=n))
            assert v==n*ws[j]*sum(ws)**(n-1)
            point+=1
for s,c,h,e in product((False,True),repeat=4):
    if (s or c) and ((not e) or s or h) and e and not(c and h):
        assert s
        seed+=1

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
for _ in range(150):
    n=6; m=3
    X=[[F(rng.randint(-3,3),5) for _ in range(n)] for i in range(n)]
    K=mul(X,list(zip(*X)))
    for i in range(n): K[i][i]+=1
    G=inv(K); A=inv([r[:m] for r in K[:m]])
    assert sub(A,[r[:m] for r in G[:m]])==mul(mul(A,[r[m:] for r in K[:m]]),[r[:m] for r in G[m:]])
    schur+=1

# Parity survives exact normalized finite coefficients. Symmetric law
# and coefficient parity are tested with exact centered Gaussian moments.
def moment(n): return F(0) if n%2 else F(math.prod(range(1,n,2)))
for _ in range(160):
    # numerator and denominator polynomial moments each have parity k in
    # the scaled Y at order k; normalized quotient then vanishes odd k.
    P=[]; D=[]
    for k in range(7):
        pp=sum(F(rng.randint(-6,6),9)*moment(j) for j in range(k%2,3*k+5,2))
        dd=sum(F(rng.randint(-6,6),7)*moment(j) for j in range(k%2,3*k+3,2))
        P.append(pp); D.append(dd)
    D[0]=F(1)
    Q=[]
    for k in range(7):
        Q.append(P[k]-sum(D[j]*Q[k-j] for j in range(1,k+1)))
        assert k%2==0 or Q[-1]==0
        assert sum(D[j]*Q[k-j] for j in range(k+1))==P[k]
        parity+=1
print("exact held-gate tower",tower,"positive quotient",quot,"pointed word powers",point,"seed gates",seed,"principal inverse identities",schur,"normalized parity",parity)

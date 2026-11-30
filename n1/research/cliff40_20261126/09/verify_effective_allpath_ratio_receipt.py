"""Exact finite complete-exterior ratio and rooted source-leg controls."""
from fractions import Fraction as F
import random, math
rng=random.Random(143208)
def sign(i,j):
    return -1 if sum((j & ((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i&(1<<k))%2 else 1
def add(A,B,c=1):
    C=dict(A)
    for k,v in B.items():C[k]=C.get(k,F(0))+c*v
    return {k:v for k,v in C.items() if v}
def scale(A,c):return {k:c*v for k,v in A.items() if c*v}
def mul(A,B):
    C={}
    for i,x in A.items():
        for j,y in B.items():
            if not i&j:C[i|j]=C.get(i|j,F(0))+sign(i,j)*x*y
    return {k:v for k,v in C.items() if v}
def exp_nil(A,n):
    C=P={0:F(1)}
    for k in range(1,n+1):
        P=mul(P,A);C=add(C,scale(P,F(1,math.factorial(k))))
    return C
def norm(A,rad):
    return sum(abs(v)*math.prod(rad[i] for i in range(len(rad)) if k&(1<<i)) for k,v in A.items())
root=ratio=gauss=shift=deriv=warn=qcount=0
for _ in range(240):
    n=6;m=8
    U=[rng.randrange(2) for i in range(n)]; D={i for i in range(n) if rng.randrange(2)}
    Up=[1-u if i in D else u for i,u in enumerate(U)]
    rad=[F(rng.randint(1,5),4) for _ in range(m)]
    labels=[];L={};Lp={}
    for j in range(18):
        Y={rng.randrange(n) for _ in range(3)}
        mask=(1<<rng.randrange(m))|(1<<rng.randrange(m))
        if mask.bit_count()==1:continue
        a=F(rng.randint(-7,7),13)
        g=a*(-1)**sum(U[i] for i in Y)
        gp=a*(-1)**sum(Up[i] for i in Y)
        L=add(L,{mask:g});Lp=add(Lp,{mask:gp})
        price=norm({mask:a},rad);labels.append((Y,price))
    H=max(sum(p for Y,p in labels if x in Y) for x in range(n))
    hit=sum(p for Y,p in labels if Y&D)
    assert hit<=len(D)*H
    Delta=add(Lp,L,-1)
    assert norm(Delta,rad)<=2*len(D)*H
    root+=1
    R=mul(exp_nil(Lp,m//2),exp_nil(scale(L,-1),m//2))
    assert R==exp_nil(Delta,m//2)
    c=2*len(D)*H
    assert norm(R,rad)<=sum(c**j/math.factorial(j) for j in range(m//2+1))
    ratio+=1

# Actual matched labels carry both endpoints; connected support union
# incidence is bounded by rooting in any of each product's factors.
for _ in range(250):
    n=5;ns=6; tags=4
    def support(i,j):return set(range(min(i,j),max(i,j)+1))
    Ss=[]; bs=[]
    for k in range(23):
        i=rng.randrange(n);j=rng.randrange(n);z=rng.randrange(ns)
        Y=support(i,j)|support(i,z)
        a=F(rng.randint(1,8),19);Ss.append((i,j,Y,a))
    for k in range(20):
        i=rng.randrange(n);tag=rng.randrange(tags);z=rng.randrange(ns)
        Y=support(i,tag)|support(i,z)
        a=F(rng.randint(1,8),17);bs.append((i,tag,Y,a))
    def w(a,Y):return a*2**len(Y)
    RS=max(max(sum(w(a,Y) for i,j,Y,a in Ss if i==x),sum(w(a,Y) for i,j,Y,a in Ss if j==x)) for x in range(n))
    BS=max(sum(w(a,Y) for i,j,Y,a in Ss if x in Y) for x in range(ns))
    Rb=max(sum(w(a,Y) for i,tag,Y,a in bs if i==x) for x in range(n))
    Bb=max(sum(w(a,Y) for i,tag,Y,a in bs if x in Y) for x in range(ns))
    GP=[(Y|P|Q,a*c*d/2) for i,j,Y,a in Ss for u,t,P,c in bs if u==i for v,k,Q,d in bs if v==j]
    Dp=[(i,t,Y|P,a*c) for i,j,Y,a in Ss for v,t,P,c in bs if v==j]
    for x in range(ns):
        assert sum(w(a,Y) for Y,a in GP if x in Y)<=BS*Rb**2/2+Bb*RS*Rb
        assert sum(w(a,Y) for i,t,Y,a in Dp if x in Y)<=BS*Rb+RS*Bb
        gauss+=1;shift+=1
    for i in range(n):
        assert sum(w(a,Y) for j,t,Y,a in Dp if i==j)<=RS*Rb
        shift+=1

def mm(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def skew(n):
    A=[[F(0) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):A[i][j]=F(rng.randint(-9,9),17);A[j][i]=-A[i][j]
    return A
def quad(b,S,c):
    z={}
    for i,row in enumerate(S):
        for j,a in enumerate(row):z=add(z,scale(mul(b[i],c[j]),a))
    return z
for _ in range(250):
    n=5;m=6
    S=skew(n);X=skew(n)
    b=[{1<<j:F(rng.randint(-9,9),11) for j in range(m)} for i in range(n)]
    db=[{1<<j:F(rng.randint(-9,9),13) for j in range(m)} for i in range(n)]
    rad=[F(rng.randint(1,9),5) for j in range(m)]
    s=max(sum(map(abs,row)) for row in S);rb=max(norm(row,rad) for row in b);be=sum(norm(row,rad) for row in db);me=sum(abs(a) for row in X for a in row)
    g=add(add(scale(quad(db,S,b),F(-1,2)),scale(quad(b,mm(mm(S,X),S),b),F(1,2))),scale(quad(b,S,db),F(-1,2)))
    assert norm(g,rad)<=s*rb*be+s*s*rb*rb*me/2
    assert abs(tr(mm(S,X)))/2<=s*me/2
    lam=[{1<<i:F(1)} for i in range(n)];h=F(3,2)
    assert norm(scale(quad(lam,X,lam),F(1,2)),[h]*n)<=h*h*me/2
    deriv+=1

for _ in range(300):
    N=F(rng.randint(1,50000));xi=F(rng.randint(1,20),13);P=F(rng.randint(1,1000));v=F(rng.randint(0,30))
    H=xi*P/(64*N)*F(rng.randint(0,10),10)
    assert 2*H*4*N*v<=xi*P*v/8
    assert 2*(H/2)*4*N*v<=xi*P*v/16
    warn+=1
for L in (3,5,7,9):
    row=F(3,L**2);root_count=F(12*3*L**4,L**2)
    assert row==F(3,L**2) and root_count==36*L**2
    qcount+=1
print("changed-root charge",root,"exact exterior ratio",ratio,"Gaussian rooted price",gauss,"shift rooted-row price",shift,"literal derivative source/trace/mark",deriv,"warning budget",warn,"Q census",qcount)

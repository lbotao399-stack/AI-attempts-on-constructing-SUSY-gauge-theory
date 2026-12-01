"""Exact finite AP replay of literal polynomial derivatives; no coth used."""
from fractions import Fraction as Q
from itertools import product

idx=range(8)
def diag(ds):
    return [[d if i==j else Q(0) for j in idx] for i,d in enumerate(ds)]
def add(A,B): return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def sc(s,A): return [[s*a for a in x] for x in A]
def mm(A,B):
    return [[sum(A[i][k]*B[k][j] for k in idx) for j in idx] for i in idx]
def tr(A): return sum(A[i][i] for i in idx)
def pin(k):
    A=diag([Q(0)]*8)
    for i in idx: A[i^(1<<k)][i]=(-1)**((i&((1<<k)-1)).bit_count())
    return A
def prodseq(ms):
    M=diag([Q(1)]*8)
    for A in ms: M=mm(M,A)
    return M
def dual_trace(seq):
    return tr(prodseq([a for a,b in seq])),sum(
        tr(prodseq([b if i==j else a for i,(a,b) in enumerate(seq)]))
        for j in range(len(seq)))
def norm(a,da,z,dz): return a/z,(da*z-a*dz)/(z*z)
A,B,C=[pin(k) for k in range(3)]
count=0
for N in [6,12,18,24,30,36]:
    t=N//3
    q=[1-Q(1,N),1-Q(2,N),Q(1,2)]
    xx=[]
    for i in idx:
        x=Q(1)
        for k in range(3):
            if i>>k&1: x*=q[k]
        xx.append(x)
    X=diag(xx)
    H=diag([6-2*i.bit_count() for i in idx])
    for i in idx:
        if bool(i&1)!=bool(i&4):
            H[i^5][i]=(-1)**((i>>1)&1)
    # A common fixed similarity by sqrt(X) avoids any irrational entries.
    # In that similarity X_m -> exp(mH)X; S_m(A) -> exp(mH/2) A exp(mH/2) X.
    DX=mm(H,X)
    hpow={0:(diag([Q(1)]*8),diag([Q(0)]*8))}
    for n in range(1,N+1):
        P,dP=hpow[n-1]
        hpow[n]=(mm(P,X),add(mm(dP,X),mm(P,DX)))
    z,dz=tr(hpow[N][0]),tr(hpow[N][1])
    def slot(A): return mm(A,X),sc(Q(1,2),mm(add(mm(H,A),mm(A,H)),X))
    def gp(A,B,u):
        return norm(*dual_trace([hpow[N-u-1],slot(A),hpow[u-1],slot(B)]),z,dz)
    def cc(j,u):
        x=q[j]
        return (x**u+x**(N-u))/(1+x**N)
    def dd(j): return (cc(j,t+1)-cc(j,t-1))/2
    def dp(A,B):
        r=gp(A,B,t+1);s=gp(A,B,t-1)
        return [(a-b)/2 for a,b in zip(r,s)]
    k=(q[0]+q[2])/(2*(q[0]-q[2]))
    for j,L in enumerate([A,B,C]):
        assert gp(L,L,t)[0]==cc(j,t)
        assert dp(L,L)[0]==dd(j)
        count+=2
    for u in [t-1,t,t+1]:
        assert gp(A,C,u)==(0,k*(cc(0,u)-cc(2,u)))
        assert gp(C,A,u)==gp(A,C,u)
        assert gp(add(A,C),add(A,C),u)[0]==gp(add(A,sc(-1,C)),add(A,sc(-1,C)),u)[0]
        count+=3
    W=cc(0,t)*dd(1)-cc(1,t)*dd(0)
    assert W<0
    count+=1
    for sign in [1,-1]:
        read=add(A,sc(sign,C))
        d1,d1p=dp(A,A);d2,d2p=dp(B,B); u,up=dp(A,read)
        P=u*d2-d1*d2
        Pp=up*d2+u*d2p-d1p*d2-d1*d2p
        assert P==0 and 2*Pp/W==sign*2*k*(dd(0)-dd(2))*dd(1)/W
        count+=2
print(f"PASS: {count} exact original AP transfer/contact and signed-slope fixture checks")

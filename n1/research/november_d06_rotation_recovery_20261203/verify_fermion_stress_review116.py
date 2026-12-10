#!/usr/bin/env python3
"""Independent finite exact (prime field and rational SU2) replay of R116 source reductions.

The mod-101 matrix fixtures certify polynomial/transpose identities, not positivity,
the original ensemble or continuum asymptotics. Quaternion coefficients use Q.
"""
import numpy as np
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from math import factorial
rng=Random(16116)
p=101; I=10; inv=lambda x:pow(int(x)%p,-1,p)
assert I*I%p==p-1
half=inv(2)
def mat(x):return np.array(x,dtype=np.int64)%p
def eye(n):return np.eye(n,dtype=np.int64)
def mm(*a):
    v=a[0]
    for b in a[1:]:v=v@b%p
    return v%p
def adj(a): # represent complex structure via paired field specialization only when needed
    return a.T
def eq(a,b):return np.array_equal(a%p,b%p)
def ac(a,b):return (mm(a,b)+mm(b,a))%p
def fkron(a,b):return np.kron(a,b)%p
def tr(a):return int(np.trace(a)%p)
def det(a):
    a=a.copy()%p; n=len(a); d=1
    for k in range(n):
        js=np.nonzero(a[k:,k])[0]
        if not len(js):return 0
        j=int(js[0]+k)
        if j!=k:a[[k,j]]=a[[j,k]];d=-d
        w=int(a[k,k]);d=d*w%p
        a[k+1:]=(a[k+1:]-a[k+1:,k:k+1]*inv(w)*a[k:k+1])%p
    return d%p
def minv(a):
    n=len(a);b=np.concatenate([a.copy(),eye(n)],axis=1)%p
    for k in range(n):
        js=np.nonzero(b[k:,k])[0];assert len(js)
        j=int(js[0]+k);b[[k,j]]=b[[j,k]]
        b[k]=b[k]*inv(b[k,k])%p
        for j in range(n):
            if j!=k:b[j]=(b[j]-b[j,k]*b[k])%p
    return b[:,n:]

# Actual all-AP two-dimensional Wilson stencil with noncommuting compact
# adjoint transports and nonconstant lower-bond anchor f (other shifts fixed).
# Work directly in the original temporal spin basis (2), D=(m+4)-sum H.
e2=eye(2);eps=mat([[0,1],[-1,0]])
pauli=[mat([[0,1],[1,0]]),mat([[0,-I],[I,0]]),mat([[1,0],[0,-1]])]
zero=np.zeros((2,2),dtype=np.int64)
def block(a,b,c,d):return np.block([[a,b],[c,d]])%p
gam_t=block(e2,zero,zero,-e2);gam_s=block(zero,I*pauli[0],-I*pauli[0],zero)
C4=block(zero,eps,eps,zero)
C4i=-C4
assert eq(mm(C4,gam_t),-mm(gam_t.T,C4)) and eq(mm(C4,gam_s),-mm(gam_s.T,C4))
Nt=4;Ns=3;sites=list(product(range(Nt),range(Ns)));V=len(sites);gdim=3*V;dim=4*gdim
rot=[mat([[0,-1,0],[1,0,0],[0,0,1]]),mat([[1,0,0],[0,0,-1],[0,1,0]]),mat([[0,0,1],[0,1,0],[-1,0,0]])]
assert not eq(mm(rot[0],rot[1]),mm(rot[1],rot[0]))
def shift(axis):
    M=np.zeros((gdim,gdim),dtype=np.int64)
    for k,(t,s) in enumerate(sites):
        z=[t,s];z[axis]=(z[axis]+1)%[Nt,Ns][axis];l=sites.index(tuple(z))
        sg=-1 if [t,s][axis]==[Nt,Ns][axis]-1 else 1
        M[3*k:3*k+3,3*l:3*l+3]=(sg*rot[rng.randrange(3)])%p
    assert eq(mm(M,M.T),eye(gdim))
    return fkron(eye(4),M)
T=shift(0);S=shift(1);assert not eq(mm(T,S),mm(S,T))
Id=eye(dim);C=fkron(C4,eye(gdim));Ci=-C
gamma=fkron(gam_t,eye(gdim));gs=fkron(gam_s,eye(gdim))
Pp=half*(Id+gamma)%p;Pm=half*(Id-gamma)%p
Qs=half*(S-S.T)%p;Qt=half*(T-T.T)%p
H=(mm(Pm,T)+mm(Pp,T.T))%p
def sharp(a): return mm(Ci,a.T,C)
assert eq(sharp(H),H);assert eq(mm(H,H.T),Id)
# D_s isolated from temporal part; includes spatial adjoint shift and a
# deterministic scalar mass (remaining spatial contributions may be absent
# here: polynomial identities tolerate any pure slice D_s).
aa=17
Ds=(aa*Id-half*(S+S.T)+mm(gs,Qs))%p
D=(Ds-H)%p;assert eq(sharp(Ds),Ds);assert eq(sharp(D),D)
native=0;coherent=0
for _ in range(5):
    fs=[rng.randrange(1,p) for _ in sites]
    f=fkron(eye(4),np.diag(np.repeat(fs,3)))
    fb=mm(T.T,f,T); h=(f+fb)%p
    Hf=(mm(Pm,f,T)+mm(Pp,T.T,f))%p
    Bf=(-mm(Pm,f,T)+mm(Pp,T.T,f))%p
    G=(mm(Pm,f)+mm(Pp,fb))%p
    Gs=sharp(G)
    assert eq(Hf,mm(G,H));assert eq(Hf,mm(H,Gs));assert eq(Bf,mm(gamma,Hf))
    K=half*ac(Bf,Qt)%p
    assert eq(K,inv(4)*(h-mm(H,h,H)))
    A0=(-mm(h,Ds)+half*mm(h,D))%p
    assert eq(mm(H,h,H)-mm(Ds,h,Ds),mm(sharp(A0),D)+mm(D,A0))
    assert tr(A0)==(-6*aa*sum(fs[k]+fs[sites.index(((t-1)%Nt,s))] for k,(t,s) in enumerate(sites)))%p
    L=mm(gamma,Gs,Qs);Ls=sharp(L)
    Koff=half*ac(Bf,Qs)%p; Kpure=half*(mm(Ds,L)+mm(Ls,Ds))%p
    assert eq(Koff,half*(mm(H,L)+mm(Ls,H)))
    assert eq(Koff-Kpure,-half*(mm(D,L)+mm(Ls,D)))
    assert tr(L)==0
    vv=slice(2*gdim,4*gdim);uv=slice(0,2*gdim)
    r=inv(aa); B=r*Ds[vv,vv]%p
    # actual upper block = -eps A; set A=eps r Ds_uv; A^dagger fixed
    # algebraically by lower block = -A^dagger eps in (2),(4).
    E=fkron(eps,eye(gdim)); A=mm(E,r*Ds[uv,vv]);Ad=mm(r*Ds[vv,uv],E)
    assert eq(A.T,-A);assert eq(Ad.T,-Ad);assert eq(B.T,B)
    assert eq(Kpure[vv,vv],-inv(2*r)*(mm(B,fb[vv,vv],Qs[vv,vv])+mm(Qs[vv,vv],f[vv,vv],B)))
    Kd=(h-mm(Ds,h,Ds))%p;hv=h[vv,vv]
    assert eq(Kd[vv,vv],hv-inv(r*r)*(mm(B,hv,B)-mm(Ad,hv,A)))
    assert eq(mm(E,Kd[uv,vv]),-inv(r*r)*(mm(B,hv,A)+mm(A,hv,B)))
    assert eq(mm(Kd[vv,uv],E),-inv(r*r)*(mm(Ad,hv,B)+mm(B,hv,Ad)))
    native+=11;coherent+=4

# Independent rational quaternion derivative of all four true clover loops
# with each targeted stored-link left derivative and each color component.
def qadd(a,b):return tuple(x+y for x,y in zip(a,b))
def qneg(a):return tuple(-x for x in a)
def qsc(s,a):return tuple(s*x for x in a)
def qmul(a,b):
    t,x,y,z=a;u,v,w,h=b
    return(t*u-x*v-y*w-z*h,t*v+x*u+y*h-z*w,t*w-x*h+y*u+z*v,t*h+x*w-y*v+z*u)
def qi(a):return (a[0],-a[1],-a[2],-a[3])
q0=(Q(0),)*4;q1=(Q(1),Q(0),Q(0),Q(0))
qgs=[tuple(Q(1,2) if j==a+1 else Q(0) for j in range(4)) for a in range(3)]
N=3; xs=list(product(range(N),repeat=3))
def move(x,k,s):return tuple((v+s)%N if j==k else v for j,v in enumerate(x))
pool=[q1]
for a in range(3):
    for t,u in [(Q(3,5),Q(4,5)),(Q(5,13),Q(-12,13)),(Q(7,25),Q(24,25))]:
        pool.append(tuple(t if j==0 else u if j==a+1 else Q(0) for j in range(4)))
links={(x,k):rng.choice(pool) for x in xs for k in range(3)}
def dmul(a,b):return qmul(a[0],b[0]),qadd(qmul(a[1],b[0]),qmul(a[0],b[1]))
def link_dual(x,k,target,a):
    q=links[(x,k)]
    return q,qmul(qgs[a],q) if (x,k)==target else q0
def dinv(a):return qi(a[0]),qneg(qmul(qmul(qi(a[0]),a[1]),qi(a[0])))
def path(x,word,target,a):
    d=(q1,q0)
    for k,s in word:
        if s<0:x=move(x,k,-1)
        q=link_dual(x,k,target,a);d=dmul(d,q if s>0 else dinv(q))
        if s>0:x=move(x,k,1)
    return d
def clover(x,v,m,target,a):
    words=[[(v,1),(m,1),(v,-1),(m,-1)],[(m,1),(v,-1),(m,-1),(v,1)],[(v,-1),(m,-1),(v,1),(m,1)],[(m,-1),(v,1),(m,1),(v,-1)]]
    f=q0;df=q0
    for word in words:
        q,d=path(x,word,target,a)
        # F=1/8 (q-q^-1), matrix quaternion. Its Lie coefficients
        # equal 2*imag quaternion(F) in the T=-i sigma/2 convention.
        qn,dn=dinv((q,d));f=qadd(f,qsc(Q(1,8),qadd(q,qneg(qn))));df=qadd(df,qsc(Q(1,8),qadd(d,qneg(dn))))
    return f,df
curv=0
for x in xs:
    for v,m in product(range(3),repeat=2):
        if v==m:continue
        y=move(x,m,1);tgt=(x,m);a1=a2=Q(0)
        for j in range(3):
            F=clover(x,v,m,tgt,j)
            Fy=clover(y,v,m,tgt,j);U=link_dual(x,m,tgt,j)
            trp=dmul(dmul(U,Fy),dinv(U))
            a1+=2*F[1][j+1];a2+=2*trp[1][j+1]
        p1=path(x,[(v,1),(m,1),(v,-1),(m,-1)],tgt,0)[0][0]
        p0=path(move(x,v,-1),[(v,1),(m,1),(v,-1),(m,-1)],tgt,0)[0][0]
        assert a1==a2==Q(3,4)*(p0-p1),(x,v,m,a1,a2,p0,p1)
        curv+=1

# Complete finite Fock representation independent of author's checker, with
# a dense inverse B connecting disjoint raw marks. No truncation of occupation.
# The finite field treats A^dagger as separate transpose of a real fixture.
n=6; V=1<<n
cs=[]
for k in range(n):
    c=np.zeros((V,V),dtype=np.int64)
    for s in range(V):
        if (s>>k)&1:c[s^(1<<k),s]=(-1)**((s&((1<<k)-1)).bit_count())%p
    cs.append(c)
cts=[c.T for c in cs]
def Gamma(M):
    Z=np.zeros((V,V),dtype=np.int64)
    for k in range(n+1):
        ix=list(combinations(range(n),k))
        for a,b in product(ix,repeat=2):
            s=sum(1<<j for j in a);t=sum(1<<j for j in b)
            Z[s,t]=det(M[np.ix_(a,b)]) if k else 1
    return Z
def expnil(K):
    tot=eye(V);term=eye(V)
    for k in range(1,n//2+1):term=inv(k)*mm(K,term)%p;tot=(tot+term)%p
    assert not np.any(mm(term,K))
    return tot
def mapmono(F,word):
    # Eq(8): ψ list before barψ list, with Grassmann permutation sign,
    # retain order inside lists; repeated generators make the word zero.
    if len(set(word))!=len(word):return np.zeros((V,V),dtype=np.int64)
    sign=(-1)**sum(a[0]>b[0] for j,a in enumerate(word) for b in word[j+1:])
    fs=[cs[k] for (t,k) in word if t==0]
    gs=[cts[k] for (t,k) in word if t==1]
    assert len(word)%2==0
    return (sign*pow(inv(3),len(word)//2,p)*mm(*(fs+[F]+gs)))%p
def transfer(F,poly):
    Z=np.zeros((V,V),dtype=np.int64)
    for coef,word in poly:Z=(Z+int(coef)*mapmono(F,word))%p
    return Z
def quad(M):return [(int(M[i,j]),[(1,i),(0,j)]) for i,j in product(range(n),repeat=2) if M[i,j]]
def pairpoly(i,j,t,coef):return [(coef,[(t,i),(t,j)])]
def cross(poly,q):return [(a*b,wa+wb) for a,wa in poly for b,wb in q]
def Fock_case():
    r=3
    B=eye(n)*17;A=np.zeros((n,n),dtype=np.int64)
    for j in range(n-1):
        z=rng.randrange(1,5);B[j,j+1]=B[j+1,j]=z
    # A local pairing, disjoint supports x=[0,1,2], y=[3,4,5] for the marks.
    for j,k in [(0,1),(0,2),(3,5),(4,5),(2,3)]:
        z=rng.randrange(1,6);A[j,k]=z;A[k,j]=-z
    B%=p;A%=p;Bd=minv(B)
    pairA=sum((A[i,j]*mm(cs[i],cs[j]) for i,j in product(range(n),repeat=2)),np.zeros((V,V),dtype=np.int64))%p
    L=expnil((-inv(2*r)*pairA)%p)
    C=det(B)*mm(L,Gamma(r*Bd%p),L.T)%p
    u=[(cts[k]+sum((int(A[k,j])*inv(r)*cs[j] for j in range(n)),np.zeros((V,V),dtype=np.int64)))%p for k in range(n)]
    w=[x.T for x in u]
    for k in range(n):
        assert eq(sum((int(B[k,i])*mm(C,cts[i]) for i in range(n))),r*mm(u[k],C))
        assert eq(sum((int(B[k,i])*mm(cs[i],C) for i in range(n))),r*mm(C,w[k]))
    data=[]
    for k,j,ik,ik2 in [(0,1,0,2),(5,4,5,3)]:
        M1=np.zeros((n,n),dtype=np.int64);M2=M1.copy()
        M1[k,j]=rng.randrange(1,p);M2[j,k]=rng.randrange(1,p)
        left=(-int(M1[k,j])*mm(cs[j],u[k]))%p
        right=(-int(M2[j,k])*mm(w[k],cts[j]))%p
        poly=quad(mm(B,M1)+mm(M2,B))
        assert eq(transfer(C,poly),mm(left,C)+mm(C,right))
        # Include independent pure-type pair terms on both sides.
        poly+=pairpoly(ik,ik2,0,7)+pairpoly(ik2,j,1,11)
        left=(left+7*inv(r)*mm(cs[ik],cs[ik2]))%p
        right=(right+11*inv(r)*mm(cts[ik2],cts[j]))%p
        assert eq(transfer(C,poly),mm(left,C)+mm(C,right))
        data.append((poly,left,right))
    (x,a,b),(y,c,d)=data
    raw=transfer(C,cross(x,y))
    exact=(mm(a,c,C)+mm(a,C,d)+mm(c,C,b)+mm(C,b,d))%p
    assert eq(raw,exact)
    # Overlap is in general NOT multiplicative: deliberately drop the
    # true slot correction when both source labels are identical.
    assert not eq(transfer(C,cross(x,x)),mm(a,a,C)+2*mm(a,C,b)+mm(C,b,b))
    # A genuinely nondivisible mixed source M_res (symmetric here) retains
    # its vacuum trace subtraction; this is an exact test with an algebraic
    # Q^2=r B^-1 fixture (choose simple symmetric invertible Q).
    Qx=eye(n)*4
    Qx[0,1]=Qx[1,0]=1
    Qx[3,4]=Qx[4,3]=2
    Bx=r*minv(mm(Qx,Qx))%p
    J=mm(L,Gamma(Qx))
    Cx=mm(J,J.T); Ji=minv(J)
    M=eye(n);M[1,4]=M[4,1]=2
    Dm=inv(r)*mm(Qx,M,Qx)%p
    dg=sum((int(Dm[i,j])*mm(cts[i],cs[j]) for i,j in product(range(n),repeat=2)),np.zeros((V,V),dtype=np.int64))%p
    candidate=(dg-tr(Dm)*eye(V))%p
    assert eq(mm(Ji,transfer(Cx,quad(M)),Ji.T),candidate)
    assert not eq(candidate,dg)
    return 1
fock=sum(Fock_case() for _ in range(3))

# True ordered endpoints, arbitrary non-Hermitian L/R; finite exact
# complex fourth-root clock z in F101 (use even period N=4).
clock=0;wrap=0
for _ in range(20):
    n=3
    Z=np.diag([1,2,4])
    lx,rx,ly,ry=(mat([[rng.randrange(-5,6) for _ in range(n)] for __ in range(n)]) for _ in range(4))
    powers=[np.diag([pow(x,k,p) for x in [1,2,4]]) for k in range(5)]
    N=4
    def cf(a,b,t):return tr(mm(powers[N-t],a,powers[t],b))
    sx=(mm(lx,Z)+mm(Z,rx))%p; sy=(mm(ly,Z)+mm(Z,ry))%p
    c=[(cf(lx,ly,0)+cf(rx,ry,0)+cf(lx,ry,1)+cf(rx,ly,N-1))%p]
    for t in range(1,N):
        direct=tr(mm(powers[N-t-1],sx,powers[t-1],sy))
        assert direct==(cf(lx,ly,t)+cf(rx,ry,t)+cf(lx,ry,t+1)+cf(rx,ly,t-1))%p
        c.append(direct);clock+=1
    for z in [I,p-1,p-I]:
        w=lambda t:pow(z,-t,p)
        F=lambda a,b:sum(w(t)*cf(a,b,t) for t in range(N))%p
        actual=sum(w(t)*c[t] for t in range(N))%p
        endpoint=z*tr(mm(powers[N],mm(ry,lx)-mm(lx,ry)))%p
        predicted=(F(lx,ly)+F(rx,ry)+z*F(lx,ry)+inv(z)*F(rx,ly)+endpoint)%p
        assert actual==predicted
        wrap+=bool(endpoint);clock+=1
assert wrap>0
print(f"PASS R116 independent fermion review: {native} AP Wilson/EOM/trace identities; {coherent} coherent blocks; {curv} full rational clover divergences; {fock} complete six-mode Gaussian/CAR coincidence and vacuum-trace fixtures; {clock} ordered non-Hermitian clock identities ({wrap} nonzero cyclic contacts)")

# Independent strengthened diagonal source map (finite field exact CAR).
diag=0
for seed in range(8):
    n=6;V=1<<n;r=3
    B=eye(n)*13
    A=np.zeros((n,n),dtype=np.int64);Ad=A.copy()
    for i in range(n-1):
        q=rng.randrange(1,6);B[i,i+1]=B[i+1,i]=q
    for i,j in combinations(range(n),2):
        q=rng.randrange(-6,7);a=rng.randrange(-4,5)
        A[i,j]=q;A[j,i]=-q;Ad[i,j]=a;Ad[j,i]=-a
    B%=p;A%=p;Ad%=p
    ann=sum((int(A[i,j])*mm(cs[i],cs[j]) for i,j in product(range(n),repeat=2)),np.zeros((V,V),dtype=np.int64))%p
    cre=sum((int(Ad[i,j])*mm(cts[i],cts[j]) for i,j in product(range(n),repeat=2)),np.zeros((V,V),dtype=np.int64))%p
    C=det(B)*mm(expnil(-inv(2*r)*ann%p),Gamma(r*minv(B)%p),expnil(-inv(2*r)*cre%p))%p
    h=np.diag([rng.randrange(1,p) for _ in range(n)])
    M=(h-inv(r*r)*(mm(B,h,B)-mm(Ad,h,A)))%p
    P=(-inv(r*r)*(mm(B,h,A)+mm(A,h,B)))%p
    Pb=(-inv(r*r)*(mm(Ad,h,B)+mm(B,h,Ad)))%p
    poly=quad(M)
    for i,j in product(range(n),repeat=2):
        if i!=j:
            poly += pairpoly(i,j,0,int(half*P[i,j]%p))+pairpoly(i,j,1,int(half*Pb[i,j]%p))
    raw=transfer(C,poly)
    rhs=(inv(r*r)*tr(mm(h,B))*C-inv(r)*sum((int(h[k,k])*(mm(cs[k],C,cts[k])+mm(cts[k],C,cs[k])) for k in range(n))))%p
    assert eq(raw,rhs),seed
    assert not eq(raw,rhs-inv(r*r)*tr(mm(h,B))*C)
    diag+=1
print('PASS strengthened diagonal:',diag,'independent six-mode, nonconstant h, independent pair blocks A,Ad and dense B^-1 fixtures')

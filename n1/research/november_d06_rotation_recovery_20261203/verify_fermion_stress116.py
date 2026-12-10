#!/usr/bin/env python3
"""Exact finite checks for R116 genuine clock-forward E14 source identities.
No attempt at numerical physical covariance/continuum proof.
"""
from fractions import Fraction as Fq
from itertools import combinations, product
import random
import sympy as sp

# Rational unit quaternions: e_i=-i sigma_i.
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(t,a): return tuple(t*x for x in a)
def mul(a,b):
    s,x,y,z=a; t,u,v,w=b
    return (s*t-x*u-y*v-z*w,s*u+t*x+y*w-z*v,
            s*v+t*y+z*u-x*w,s*w+t*z+x*v-y*u)
def inv(a): return (a[0],-a[1],-a[2],-a[3])
zero=(Fq(0),)*4
one=(Fq(1),Fq(0),Fq(0),Fq(0))
gens=[tuple(Fq(int(j==i),2) for j in range(4)) for i in range(1,4)]
units=[one,(-Fq(1),Fq(0),Fq(0),Fq(0)),(Fq(1,2),)*4]
units += [tuple(Fq(3,5) if j==0 else Fq(sign*4,5) if j==i else Fq(0)
                for j in range(4)) for i in range(1,4) for sign in (-1,1)]
assert all(mul(q,inv(q))==one for q in units)

# The literal four E14 clovers (nu before mu). Derivative with left tangent.
N=4
def shift2(x,i,sign):
    y=list(x); y[i]=(y[i]+sign)%N; return tuple(y)
def dual_mul(a,b):
    x,dx=a; y,dy=b
    return mul(x,y), add(mul(dx,y),mul(x,dy))
def dual_inv(a): return inv(a[0]),inv(a[1])
def edge_dual(U,e,mark,g):
    x=U[e]
    return x,mul(g,x) if e==mark else zero
def loop(U,x,steps,mark=None,g=zero):
    y=x; q=(one,zero)
    for i,sign in steps:
        if sign==1:
            q=dual_mul(q,edge_dual(U,(y,i),mark,g))
            y=shift2(y,i,1)
        else:
            y=shift2(y,i,-1)
            q=dual_mul(q,dual_inv(edge_dual(U,(y,i),mark,g)))
    assert y==x
    return q
def clover(U,x,nu,mu,mark,g):
    steps=[(nu,1),(mu,1),(nu,-1),(mu,-1)]
    out=(zero,zero)
    for i in range(4):
        q,dq=loop(U,x,steps[i:]+steps[:i],mark,g)
        out=(add(out[0],scale(Fq(1,8),add(q,scale(-1,inv(q))))),
             add(out[1],scale(Fq(1,8),add(dq,scale(-1,inv(dq))))))
    return out
rng=random.Random(2959)
ncl=0
for seed in range(8):
    U={(x,i):rng.choice(units) for x in product(range(N),repeat=2) for i in (0,1)}
    for x,mu in U:
        nu=1-mu; y=shift2(x,mu,1); e=x,mu
        dx=dy=Fq(0)
        for i,g in enumerate(gens,1):
            Fx=clover(U,x,nu,mu,e,g)
            Fy=clover(U,y,nu,mu,e,g)
            u=edge_dual(U,e,e,g)
            transported=dual_mul(dual_mul(u,Fy),dual_inv(u))
            dx+=2*Fx[1][i]; dy+=2*transported[1][i]
        steps=[(nu,1),(mu,1),(nu,-1),(mu,-1)]
        p0=loop(U,x,steps)[0][0]
        pm=loop(U,shift2(x,nu,-1),steps)[0][0]
        expected= Fq(3,4)*(pm-p0)  # 3/8 fundamental trace difference.
        assert dx==dy==expected,(dx,dy,expected,e)
        ncl+=1

# Exact Wilson spin/charge matrix and actual AP transported shifts.
I=sp.I; R=sp.Rational
Id=sp.eye
eps=sp.Matrix([[0,1],[-1,0]])
sig=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-I],[I,0]]),
     sp.diag(1,-1)]
z2=sp.zeros(2)
gamma0=sp.diag(1,1,-1,-1)
gamma=[gamma0]+[sp.BlockMatrix([[z2,I*s],[-I*s,z2]]).as_explicit() for s in sig]
Csmall=sp.BlockMatrix([[z2,eps],[eps,z2]]).as_explicit()
def kron(a,b): return sp.kronecker_product(sp.SparseMatrix(a),sp.SparseMatrix(b))
def ad(q):
    columns=[]
    for i in range(1,4):
        v=tuple(Fq(int(j==i)) for j in range(4))
        columns.append(mul(mul(q,v),inv(q))[1:])
    return sp.Matrix(3,3,lambda i,j:R(columns[j][i].numerator,columns[j][i].denominator))
def full_eq(a,b):
    # exact expressions with SymPy complex entries expanded.
    d=sp.SparseMatrix(a-b)
    return all(sp.expand(v)==0 for v in d.todok().values())
nm=0
# Work on actual four spin and three color fields in a two-direction subfixture.
# The other pure spatial directions add identical charge-selfadjoint terms and
# are not needed for this finite temporal identity.
nt,ns=4,4
space=list(product(range(nt),range(ns))); idx={x:i for i,x in enumerate(space)}
size=3*len(space); unit=sp.eye(4*size)
for seed in range(2):
    shifts=[]
    for a,period in enumerate((nt,ns)):
        d={}
        for x in space:
            y=list(x); s= -1 if x[a]==period-1 else 1
            y[a]=(x[a]+1)%period; y=tuple(y)
            adj=ad(rng.choice(units))*s
            for i,j in product(range(3),repeat=2):
                if adj[i,j]: d[3*idx[x]+i,3*idx[y]+j]=adj[i,j]
        shifts.append(sp.SparseMatrix(size,size,d))
    C=kron(Csmall,Id(size)); gam=[kron(g,Id(size)) for g in gamma[:2]]
    charge=lambda M:-C*M.T*C
    T=[kron(Id(4),t) for t in shifts]
    PP=[(unit-g)/2 for g in gam]; PQ=[(unit+g)/2 for g in gam]
    m=R(-1,37)
    D=(4+m)*unit-sum((PP[i]*T[i]+PQ[i]*T[i].T for i in range(2)),sp.SparseMatrix(4*size,4*size,{}))
    H=PP[0]*T[0]+PQ[0]*T[0].T; Ds=D+H
    fweights={x:rng.randrange(-3,4) for x in space}; f0=sp.diag(*(fweights[x] for x in space for k in range(3)))
    f=kron(Id(4),f0); ff=T[0].T*f*T[0]; h=f+ff
    Hf=PP[0]*f*T[0]+PQ[0]*T[0].T*f; Bf=gam[0]*Hf
    G=PP[0]*f+PQ[0]*ff; Gq=charge(G)
    assert full_eq(D,charge(D)) and full_eq(Ds,charge(Ds)); nm+=2
    assert full_eq(Hf,G*H) and full_eq(Hf,H*Gq); nm+=2
    N0=(T[0]-T[0].T)/2
    K=(Bf*N0+N0*Bf)/2
    assert full_eq(4*K,h-H*h*H); nm+=1
    A0=-h*Ds+h*D/2
    assert full_eq(H*h*H-Ds*h*Ds,charge(A0)*D+D*A0); nm+=1
    assert sp.expand(sp.trace(A0)+(4+m)*sp.trace(h)/2)==0; nm+=1
    N1=(T[1]-T[1].T)/2
    L=gam[0]*Gq*N1; Lq=charge(L); K2=(Bf*N1+N1*Bf)/2
    assert full_eq(K2,(H*L+Lq*H)/2); nm+=1
    assert full_eq(2*K2-(Ds*L+Lq*Ds),-(Lq*D+D*L)); nm+=1
    assert sp.trace(L)==0; nm+=1
    # actual 2-spin color coherent block B/A in pure spatial slice
    epsbig=kron(eps,Id(size)); B=Ds[2*size:,2*size:]*R(1,4)
    Ap=epsbig*Ds[:2*size,2*size:]*R(1,4)
    assert full_eq(B,B.T) and full_eq(Ap,-Ap.T); nm+=2
    r=R(1,4)
    assert full_eq(Ds[2*size:,:2*size]*r,-Ap.H*epsbig); nm+=1
    mixed=(Ds*L+Lq*Ds)[2*size:,2*size:]/2
    fs=f[2*size:,2*size:]; fb=ff[2*size:,2*size:]; Ns=N1[2*size:,2*size:]
    assert full_eq(mixed,-(B*fb*Ns+Ns*fs*B)/(2*r)); nm+=1
    hs=h[2*size:,2*size:]
    mk=(h-Ds*h*Ds)[2*size:,2*size:]
    assert full_eq(mk,hs-(B*hs*B-Ap.H*hs*Ap)/(r*r)); nm+=1
    pk=epsbig*(h-Ds*h*Ds)[:2*size,2*size:]
    assert full_eq(pk,-(B*hs*Ap+Ap*hs*B)/(r*r)); nm+=1
    pb=(h-Ds*h*Ds)[2*size:,:2*size]*epsbig
    assert full_eq(pb,-(Ap.H*hs*B+B*hs*Ap.H)/(r*r)); nm+=1

# Actual finite Gaussian Fock exterior maps, all occupancies.
n=4; dim=1<<n
def annih(i):
    d={}
    for m in range(dim):
        if m>>i&1:
            d[m^(1<<i),m]=(-1)**((m&((1<<i)-1)).bit_count())
    return sp.SparseMatrix(dim,dim,d)
c=[annih(i) for i in range(n)]; cd=[z.H for z in c]
IdF=sp.eye(dim); Zf=sp.zeros(dim)
def dGamma(M):
    return sum((M[i,j]*cd[i]*c[j] for i,j in product(range(n),repeat=2)),Zf)
def Gamma(M):
    # determinant-minor exterior powers, no truncation of occupations.
    out=sp.zeros(dim)
    for a,b in product(range(dim),repeat=2):
        aa=[i for i in range(n) if a>>i&1]; bb=[i for i in range(n) if b>>i&1]
        if len(aa)==len(bb): out[a,b]=M.extract(aa,bb).det() if aa else 1
    return out
def gauss(B,A,r):
    pair=-sum((c[i]*A[i,j]*c[j] for i,j in product(range(n),repeat=2)),Zf)/(2*r)
    L=IdF
    p=IdF
    for k in range(1,n//2+1):
        p=p*pair/k; L=L+p
    return L*Gamma(r*B.inv())*L.H*B.det(),L

r=R(1,4)
B=sp.diag(R(2,3),R(3,4),R(5,6),R(4,5))
A=sp.zeros(n)
for i in range(n-1):
    B[i,i+1]=B[i+1,i]=R(1+i,40)
    A[i,i+1]=(1+I*(i+1))*R(1,70); A[i+1,i]=-A[i,i+1]
C,L=gauss(B,A,r); P=A/r
u=[cd[k]+sum((P[k,j]*c[j] for j in range(n)),Zf) for k in range(n)]
w=[v.H for v in u]; nCAR=0
for k in range(n):
    assert full_eq(sum((B[k,i]*C*cd[i] for i in range(n)),Zf),r*u[k]*C); nCAR+=1
    assert full_eq(sum((B[k,j]*c[j]*C for j in range(n)),Zf),r*C*w[k]); nCAR+=1

# Source polynomials as ordered Grassmann words, literal source Eq(8).
def source_map(terms,C):
    out=Zf.copy()
    for a,word in terms:
        if not a or len(set(word))<len(word): continue
        ps=[i for typ,i in word if typ=='p']; bs=[i for typ,i in word if typ=='b']
        sign=(-1)**sum(t=='b' and s=='p' for k,(t,_) in enumerate(word) for s,_ in word[k+1:])
        term=C
        for i in reversed(ps): term=c[i]*term
        for i in bs: term=term*cd[i]
        assert len(word)%2==0
        out+=a*sign*term/r**(len(word)//2)
    return out
def mixed_terms(M):
    return [(M[i,j],(('b',i),('p',j))) for i,j in product(range(n),repeat=2) if M[i,j]]
def left(M1): return -sum((M1[k,j]*c[j]*u[k] for k,j in product(range(n),repeat=2)),Zf)
def right(M2): return -sum((M2[i,k]*w[k]*cd[i] for i,k in product(range(n),repeat=2)),Zf)
for k,j in product(range(n),repeat=2):
    E=sp.zeros(n); E[k,j]=1+I
    assert full_eq(source_map(mixed_terms(B*E),C),left(E)*C); nCAR+=1
    assert full_eq(source_map(mixed_terms(E*B),C),C*right(E)); nCAR+=1

def fixture(x,typ,coeff):
    e=sp.zeros(n); e[x,x]=coeff
    if typ=='left': return mixed_terms(B*e),left(e),Zf
    if typ=='right': return mixed_terms(e*B),Zf,right(e)
    if typ=='pair':
        j=x+1 if x==0 else x-1
        return [(coeff,(('p',x),('p',j)))],coeff*c[x]*c[j]/r,Zf
    if typ=='bar':
        j=x+1 if x==0 else x-1
        return [(coeff,(('b',x),('b',j)))],Zf,coeff*cd[x]*cd[j]/r
    raise ValueError(typ)
def multiply_terms(a,b): return [(x*y,u+v) for x,u in a for y,v in b]
types=('left','right','pair','bar')
nc=0; ntouch=0
for a,b in product(types,repeat=2):
    s,Lx,Rx=fixture(0,a,R(3,7)); z,Ly,Ry=fixture(3,b,1-I)
    want=source_map(multiply_terms(s,z),C)
    got=Lx*Ly*C+Lx*C*Ry+Ly*C*Rx+C*Rx*Ry
    assert full_eq(want,got),(a,b)
    nc+=1
    z,Ly,Ry=fixture(0,b,1-I)
    want=source_map(multiply_terms(s,z),C)
    got=Lx*Ly*C+Lx*C*Ry+Ly*C*Rx+C*Rx*Ry
    if not full_eq(want,got): ntouch+=1
assert ntouch>0

# Full diagonal kinetic source: the actual B and A blocks cancel to bare flips.
nflip=0
for weights in ((1,1,1,1),(1,0,0,0),(0,0,0,1),(2,-3,5,-7)):
    h=sp.diag(*weights); mixed=h-(B*h*B-A.H*h*A)/r**2
    pair=-(B*h*A+A*h*B)/r**2
    barpair=-(A.H*h*B+B*h*A.H)/r**2
    words=mixed_terms(mixed)
    words += [(pair[i,j]/2,(('p',i),('p',j))) for i,j in product(range(n),repeat=2) if pair[i,j]]
    words += [(barpair[i,j]/2,(('b',i),('b',j))) for i,j in product(range(n),repeat=2) if barpair[i,j]]
    flip=sp.trace(h*B)*C/r**2 - sum((h[k,k]*(c[k]*C*cd[k]+cd[k]*C*c[k]) for k in range(n)),Zf)/r
    assert full_eq(source_map(words,C),flip); nflip+=1

# Cholesky number-preserving relative mixed coefficient, including vacuum trace.
Q=sp.diag(R(1,2),R(2,3),R(3,4),R(4,5))
Bd=r*(Q.inv()*Q.inv()); Fd,Ld=gauss(Bd,A,r)
J=Ld*Gamma(Q); F0=Fd/Bd.det()
M=sp.diag(R(2,3),R(3,5),R(1,7),R(4,9)); M[0,2]=1+I; M[2,0]=1-I
relative=J.inv()*source_map(mixed_terms(M),F0)*J.H.inv()
assert full_eq(relative,(dGamma(Q*M*Q)-sp.trace(Q*M*Q)*IdF)/r); nCAR+=1

# Spectral ordered endpoint/clock placement on arbitrary noncommuting matrices.
def Tr(M): return sp.trace(M)
X=sp.diag(1,2,3); Nclock=4; Z=Tr(X**Nclock)
nclock=0
for rep in range(9):
    def randmat(): return sp.Matrix(3,3,lambda i,j:R(rng.randrange(-3,4),7)+I*R(rng.randrange(-3,4),11))
    Lx,Rx,Ly,Ry=(randmat() for _ in range(4))
    Sx=Lx*X+X*Rx; Sy=Ly*X+X*Ry
    cov=lambda F,G,t:Tr(X**(Nclock-t)*F*X**t*G)/Z
    hist=[]
    for t in range(Nclock):
        if t:
            val=Tr(X**(Nclock-t-1)*Sx*X**(t-1)*Sy)/Z
        else:
            # Equal-site form of the disjoint identity. No assertion of disjointness
            # for these random abstract matrices; this is pure placement algebra.
            val=Tr(X**(Nclock-1)*(Lx*Ly*X+Lx*X*Ry+Ly*X*Rx+X*Rx*Ry))/Z
        # In general Tr(X^N Rx Ry) is not Tr(X^N Ry Rx); choose exact ordering.
        direct=cov(Lx,Ly,t)+cov(Rx,Ry,t)+cov(Lx,Ry,t+1)+cov(Rx,Ly,(t-1)%Nclock)
        assert sp.expand(val-direct)==0
        hist.append(val); nclock+=1
    for phase in (I,sp.Integer(-1),-I):
        ft=lambda F,G:sum(phase**(-t)*cov(F,G,t) for t in range(Nclock))
        result=ft(Lx,Ly)+ft(Rx,Ry)+phase*ft(Lx,Ry)+phase**-1*ft(Rx,Ly)
        result+=phase*Tr(X**Nclock*(Ry*Lx-Lx*Ry))/Z
        # actual periodic Hann sequence, not analytic-continuation of endpoints.
        assert sp.expand(sum(phase**(-t)*hist[t] for t in range(Nclock))-result)==0
        nclock+=1

print(f"actual rational noncommuting clover-edge divergences: {ncl}")
print(f"actual AP Wilson projector/EOM/temporal coherent matrix equalities: {nm}")
print(f"actual full finite Gaussian exterior/CAR/B identities: {nCAR}")
print(f"literal disjoint mixed/pair coincidences: {nc}; overlap contact witnesses: {ntouch}")
print(f"ordered noncommuting placement/endpoint Fourier exact equalities: {nclock}")

print(f"complete diagonal finite Gaussian flip cancellations: {nflip}")

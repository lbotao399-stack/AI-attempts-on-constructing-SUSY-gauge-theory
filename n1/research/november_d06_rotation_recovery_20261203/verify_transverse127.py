"""Finite exact checks only: native screw relocation, AP coherent sewing, positive trace / momentum prices."""
from itertools import product, permutations,combinations
from fractions import Fraction as F
from random import Random
from pathlib import Path
from hashlib import sha1
import numpy as np
import sympy as sy
rng=Random(127); root=Path(__file__).resolve().parent.parent
pins={'r126_research/transverse126.md':'52d875857ae6831d2d89666d80f4e6a7a3fdc942','r104_research/spectral104_candidate.md':'79d73d2dbc77ab897433e86002953679051fe40a','r99_research/mass_joint_momentum_candidate.md':'db41d6055454f613ec7cf72b7c08b347f4f2d4ec','r123_research/twist123.md':'d666b77730af47d779bbf22155862f2169786fce'}
for path,sha in pins.items():
    p=Path(__file__).resolve().parent/Path(path).name
    if not p.exists():p=root/path
    b=p.read_bytes();assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha
P=1009;I=next(i for i in range(P) if i*i%P==P-1);H=pow(2,-1,P)
eye=lambda n: np.eye(n,dtype='int64')
Z=np.zeros((2,2),dtype='int64')
sigma=(np.array([[0,1],[1,0]],dtype='int64'),np.array([[0,-I],[I,0]],dtype='int64'),np.diag([1,-1]))
gs=[np.block([[Z,I*s],[-I*s,Z]])%P for s in sigma]+[np.diag([1,1,-1,-1])]
e=np.array([[0,1],[-1,0]],dtype='int64')
C=np.block([[Z,e],[e,Z]])%P
assert all(np.all((C@g+(C@g).T*-1)%P==0) for g in gs)
def rot():
    p=rng.choice(list(permutations(range(3)))); inv=(-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))
    a,b=rng.choice([-1,1]),rng.choice([-1,1]);s=(a,b,a*b*inv)
    return np.array([[s[i]*int(p[i]==j) for j in range(3)] for i in range(3)],dtype='int64')
ns=(2,2,1);nr=2
xs=list(product(*(range(n) for n in ns),range(nr))); ids={x:i for i,x in enumerate(xs)}
def xshift(x,d):
    v=[x[i]+d[i] for i in range(3)];return tuple(a%n for a,n in zip(v,ns)),(-1)**(sum(a//n for a,n in zip(v,ns))%2)
def hop(x,mu,ds):
    if mu==3:
        y,sign=xshift(x,ds[x[3]]);return y+((x[3]+1)%nr,),sign*(-1 if x[3]==nr-1 else 1)
    y,sign=xshift(x,[int(i==mu) for i in range(3)]);return y+(x[3],),sign
def wil(U,ds):
    L=len(xs)*12;D=eye(L)*5;E=[0]*6
    for x in xs:
        a=slice(12*ids[x],12*ids[x]+12)
        for mu in range(4):
            y,eps=hop(x,mu,ds);b=slice(12*ids[y],12*ids[y]+12)
            D[a,b]-=eps*H*np.kron(eye(4)-gs[mu],U[x,mu])
            D[b,a]-=eps*H*np.kron(eye(4)+gs[mu],U[x,mu].T)
        for j,(m,n) in enumerate(combinations(range(4),2)):
            y=hop(x,m,ds)[0];z=hop(x,n,ds)[0]
            assert hop(y,n,ds)[0]==hop(z,m,ds)[0]
            E[j]+=np.trace(U[x,m]@U[y,n]@U[z,m].T@U[x,n].T)
    D=np.kron(eye(len(xs)),np.kron(C,eye(3)))@(D%P)%P
    assert not np.any((D+D.T)%P)
    return D,E
def pf(A):
    A=A.copy()%P;s=1
    for i in range(0,len(A)-1,2):
        nz=np.flatnonzero(A[i,i+1:])
        if len(nz)==0:return 0
        j=i+1+int(nz[0])
        if j!=i+1:
            A[[i+1,j],:]=A[[j,i+1],:];A[:,[i+1,j]]=A[:,[j,i+1]];s=-s
        u=int(A[i,i+1]);s=s*u%P
        x=A[i,i+2:];y=A[i+1,i+2:]
        A[i+2:,i+2:]=(A[i+2:,i+2:]+pow(u,-1,P)*(np.outer(y,x)-np.outer(x,y)))%P
    return s
cnt=0;zero=(0,0,0)
for d in [(0,0,0),(1,0,0),(2,0,0),(3,1,0),(-1,1,0),(0,0,1)]:
    U={(x,j):rot() for x in xs for j in range(4)}
    assert any(np.any(U[x,0]@U[x,1]!=U[x,1]@U[x,0]) for x in xs)
    old,act=wil(U,[zero,d]);UU={};perm=[];sg=[]
    for x in xs:
        y,s=xshift(x,d if x[3]==0 else zero);y=y+(x[3],)
        for mu in range(4): UU[x,mu]=U[y,mu]
        perm.extend(range(12*ids[y],12*ids[y]+12));sg.extend([s]*12)
    new,ac2=wil(UU,[d,zero]);sg=np.array(sg)
    assert ac2==act and np.array_equal(new,old[np.ix_(perm,perm)]*np.outer(sg,sg)%P)
    assert pf(old)==pf(new);cnt+=1
# Independently construct the small exterior-power trace, and the AP coherent determinant across the screw.
def Gamma(M,l):
    subs=list(combinations(range(M.rows),l));return sy.Matrix([[M.extract(a,b).det() for b in subs] for a in subs])
S=sy.Matrix([[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,0]])
Fock=0
for j in range(8):
    A,B=[sy.Matrix(4,4,[rng.randrange(-2,3) for _ in range(16)]) for _ in range(2)];T=S**j
    assert A*B!=B*A
    tr=sum((Gamma(T,k)*Gamma(A,k)*Gamma(B,k)).trace() for k in range(5))
    D=sy.eye(4).row_join(-A).col_join((B*T).row_join(sy.eye(4)))
    assert tr==D.det()==(sy.eye(4)+T*A*B).det();Fock+=1
# Any twist at a cut costs no factor in the two Hilbert-Schmidt norms.
hsc=0
for n in (2,3,4):
  for j in range(24):
    A,B=[sy.Matrix(n,n,[rng.randrange(-3,4) for _ in range(n*n)]) for _ in range(2)]
    perm=list(range(n));rng.shuffle(perm)
    U=sy.Matrix(n,n,lambda i,k:rng.choice([-1,1]) if k==perm[i] else 0)
    assert (A.T*U*B).trace()**2 <= (A.T*A).trace()*(B.T*B).trace();hsc+=1
# True integer momentum orbit veto on simultaneous source labels. No unknown degeneracy assumption.
orb=0
for N in (4,6,8):
    for p in product(range(N),repeat=3):
        for perm in permutations(range(3)):
            for e in product((1,-1),repeat=3):
                t=tuple((e[i]*p[perm[i]]-p[i])%N for i in range(3));assert sum(t)%2==0;orb+=1
# Probability triangle/translation dominance on finite physical character grids with hard checkerboard labels.
grp=list(product(range(4),range(2)));cos=(1,0,-1,0)
tri=0
for j in range(60):
    prob=[rng.randrange(5) for _ in grp];tot=sum(prob)
    # keep real, symmetric and normalized; allow some negative characters, explicitly charge their slack.
    pm={k:F(prob[i]+prob[grp.index(((-k[0])%4,k[1]))],2*tot) for i,k in enumerate(grp)}
    ph={d:sum(pm[k]*cos[(d[0]*k[0]+2*d[1]*k[1])%4] for k in grp) for d in grp}
    eps=max(0,-min(ph.values()));Iset={k for k in grp if rng.randrange(2)} or {(0,0)}
    f={k:F(sum(((x[0]+k[0])%4,(x[1]+k[1])%2) in Iset for x in Iset),len(Iset)) for k in grp}
    cf=sum(pm[k]*f[k] for k in grp);assert cf>=F(len(Iset),len(grp))-eps
    for u in grp:assert cf+2*eps>=sum(pm[k]*f[((k[0]-u[0])%4,(k[1]-u[1])%2)] for k in grp);tri+=1
# Exact finite Laurent coefficients of the actual multi-screw moment (root refinement).
from math import comb
coef={0:F(1)}
for m in range(1,9):
    prev=coef;coef={j:prev.get(j,0)-F(1,2)*(prev.get(j-1,0)+prev.get(j+1,0)) for j in range(-m,m+1)}
    assert all(v==F((-1)**(abs(j)%2)*comb(2*m,m+j),2**m) for j,v in coef.items()) and sum(abs(v) for v in coef.values())==2**m
# Low-energy transition incidence, tie rows, high absolute momentum vs the unequal thermal clock cost.
mt=0
for N in (4,8,12):
   for _ in range(30):
    lam=[F(rng.randrange(1,7),6) for _ in range(8)]
    Pm=[l**N/sum(a**N for a in lam) for l in lam]
    # Weighted cyclic shift is a contraction (each row/column has <=1 nonzero).
    for j in (2,3,4):
        d=lambda k:min(k%8,(-k)%8);hi={k for k in range(8) if 2*d(k)>=d(j)}
        for g in [F(1),F(4,5),F(1,2)]:
            v=F(0);lo=F(0);bot=max(lam[k] for k in hi)
            for k in range(8):
                t=(k+j)%8;a=F((k+2*t+5)%7,7)
                if lam[k]>=lam[t]>=lam[k]*g:
                    assert t in hi or k in hi;v+=Pm[k]*a*a
                    assert lam[k]<=bot/g
                    if lam[t]==lam[k]:assert k!=t
            assert v<=(1+g**(-N))*sum(Pm[k] for k in hi)
            assert v<=sum(Pm[k] for k in range(8) if lam[k]<=bot/g);mt+=1
print(f'PASS {cnt} actual 96-row Wilson–Majorana AP/noncommuting color screw relocations, Pfaffian and adjoint plaquette identities; {Fock} exact exterior/coherent screw traces; {hsc} unitary-cut HS inequalities; {orb} checkerboard orbit vetoes; {tri} concentration translates; {mt} thermal high-momentum/energy/tie budgets.')

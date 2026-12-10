"""Exact finite checks for the all-field R129 root score proof.
The scalar/DD and weighted Hessian checks use rational arithmetic; the literal
AP Wilson stencil check is over a finite field and only tests matrix algebra.
Neither validates the analytic heat-kernel bound or cofinal MGF in isolation.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha1
from random import Random
import numpy as np

HERE=Path(__file__).resolve().parent
PINS={
 "ward_derivative128.md":"29fd77e32ebe8035229eb58c143b4c627640834c",
 "ward_derivative_review128.md":"9b51677f40871fa75e2ebd728cd34b1a6f17f0df",
 "actual_scalar_source_entropy.md":"ef917c7b875f30f4472b435d31505faea48424c1",
 "compressed_gibbs_heatbath.md":"69cec95f49d52927e6a12e564e7cd27e2de68d43",
 "critical_mass_subpole_signed_chessboard.md":"f2f17d338387bba7ef075c905fcffe116fae9151",
}
def blob(b):return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
for name,pin in PINS.items():
    attempts=[HERE/name,HERE.parent/"r128_research"/name,HERE.parent/"r128_leads"/"flat_replay"/name]
    if name=="critical_mass_subpole_signed_chessboard.md":
        attempts.extend(root/"n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/input"/name for root in HERE.parents)
    assert any(p.is_file() and blob(p.read_bytes())==pin for p in attempts),name

# B=1, d is square so regularizer epsilon=1/sqrt(d) is rational.
def f(x,d):
    return F(0) if not x else (1-(1-x*x)**d)/x
def df(x,d):
    return F(d) if not x else 2*d*(1-x*x)**(d-1)-(1-(1-x*x)**d)/(x*x)
def dd(x,y,d):
    return df(x,d) if x==y else (f(x,d)-f(y,d))/(x-y)
count=0
xs=sorted(set(F(i,j) for j in range(1,12) for i in range(-j,j+1)))
for root in (1,2,3,5,8):
    d=root*root;e=F(1,root)
    for x in xs:
        assert abs(f(x,d))<=2/(abs(x)+e)
        for y in xs:
            # A generous universal constant; distinct, equal, zero and signs.
            assert abs(dd(x,y,d))*(abs(x)+e)*(abs(y)+e)<=16
            count+=1

def Z(n):return [[F(0) for _ in range(n)] for _ in range(n)]
def I(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scal(c,a):return [[c*x for x in r] for r in a]
def mm(a,b):return [[sum(x*y for x,y in zip(r,s)) for s in zip(*b)] for r in a]
def trans(a):return list(map(list,zip(*a)))
def tr(a):return sum(a[i][i] for i in range(len(a)))
def diag(v):return [[v[i] if i==j else F(0) for j in range(len(v))] for i in range(len(v))]
def pmul(a,b):
    n=len(a[0]);c=[Z(n) for _ in range(3)]
    for i in range(3):
        for j in range(3-i):
            c[i+j]=add(c[i+j],mm(a[i],b[j]))
    return c
def coeffs(H,J,d):
    n=len(H)
    # exact polynomial jet in t for L_d((H+tJ)^2), B=1, d integer.
    HH=[mm(H,H),add(mm(H,J),mm(J,H)),mm(J,J)]
    T=[add(I(n),scal(-1,HH[0])),scal(-1,HH[1]),scal(-1,HH[2])]
    cur=[I(n),Z(n),Z(n)];out=[F(0)]*3
    for k in range(1,d+1):
        cur=pmul(cur,T)
        for j in range(3):
            out[j]-=tr(cur[j])/F(4*k)
    return out
rng=Random(129004)
checks=0
O=[[F(3,5),F(-4,5),0],[F(4,5),F(3,5),0],[0,0,1]]
assert mm(trans(O),O)==I(3)
for lam in ((F(0),F(0),F(1,3)),(F(-1,2),F(0),F(1,2)),(F(-1,3),F(-1,3),F(1,4)),(F(1,2),F(2,3),F(3,4))):
    H=diag(lam)
    for d in (1,4,9,16):
        for _ in range(5):
            J=Z(3)
            for i in range(3):
                for j in range(i,3):
                    J[i][j]=J[j][i]=F(rng.randrange(-5,6),7)
            C=coeffs(H,J,d)
            Crot=coeffs(mm(mm(O,H),trans(O)),mm(mm(O,J),trans(O)),d)
            assert C==Crot
            first=sum(f(lam[i],d)*J[i][i] for i in range(3))/2
            second=sum(dd(lam[i],lam[j],d)*J[i][j]**2 for i in range(3) for j in range(3))/2
            assert C[1]==first and 2*C[2]==second
            w=[1/(abs(x)+F(1,int(d**.5))) for x in lam]
            lhs=sum(w[i]*w[j]*J[i][j]**2 for i in range(3) for j in range(3))
            rhs=tr(mm(diag([x*x for x in w]),mm(J,J)))
            assert lhs<=rhs
            checks+=1

# Exact actual four-dimensional all-AP Wilson operator on 2^4 sites, realified
# spin/color complex operator over an odd finite field. Noncommuting rational
# SU(2) rotations; the finite field checks the ordered stencil, not positivity.
P=97; half=pow(2,-1,P)
def mod(a):return np.array(a,dtype=np.int64)%P
def mmP(a,b):return (a@b)%P
def FF(x):
    x=F(x);return x.numerator*pow(x.denominator,-1,P)%P
def qmul(a,b):
    w,x,y,z=a;v,i,j,k=b
    return tuple(r%P for r in (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v))
def qinv(a):return (a[0],-a[1]%P,-a[2]%P,-a[3]%P)
pool=[tuple(FF(v) for v in q) for q in [(1,0,0,0),(F(1,2),)*4,(F(3,5),F(4,5),0,0),(F(3,5),0,F(4,5),0),(0,0,0,1)]]
def rot(q):
    return mod([qmul(qmul(q,tuple([0]+[int(i==j) for i in range(3)])),qinv(q))[1:] for j in range(3)]).T
# actual 4 complex gamma matrices: gamma_0=diag(+,+,-,-),
# gamma_j=[[0,i sigma_j],[-i sigma_j,0]], realified as [[Re,-Im],[Im,Re]].
z2=np.zeros((2,2),dtype=np.int64);z4=np.zeros((4,4),dtype=np.int64)
def realify(re,im):return mod(np.block([[re,-im],[im,re]]))
sx=mod([[0,1],[1,0]]);syi=np.array([[0,-1],[1,0]],dtype=np.int64);sz=mod([[1,0],[0,-1]])
g0=realify(np.diag([1,1,-1,-1]),z4)
g1=realify(z4,np.block([[z2,sx],[-sx,z2]]))
g2=realify(np.block([[z2,-syi],[syi,z2]]),z4)
g3=realify(z4,np.block([[z2,sz],[-sz,z2]]))
gam=[g0,g1,g2,g3];i8=np.eye(8,dtype=np.int64)
for i,j in product(range(4),repeat=2):
    assert np.array_equal((gam[i]@gam[j]+gam[j]@gam[i])%P,(2*i8 if i==j else 0*i8)%P)
    assert np.array_equal(gam[i],gam[i].T)
gamma5=gam[0]@gam[1]@gam[2]@gam[3]%P
assert np.array_equal(gamma5@gamma5%P,i8)
N=2;sites=list(product(range(N),repeat=4));siteidx={x:i for i,x in enumerate(sites)}
nf=24;n=len(sites)*nf;Id=np.eye(n,dtype=np.int64)
t=[];noncomm=0
for nu in range(4):
    T=np.zeros((n,n),dtype=np.int64)
    for x in sites:
        y=list(x);y[nu]=(x[nu]+1)%N;y=tuple(y)
        sg=-1 if x[nu]==N-1 else 1
        U=rot(pool[rng.randrange(len(pool))])
        assert np.array_equal(U.T@U%P,np.eye(3,dtype=np.int64))
        a=siteidx[x]*nf;b=siteidx[y]*nf
        T[a:a+nf,b:b+nf]=(sg*np.kron(i8,U))%P
    assert np.array_equal(T.T@T%P,Id)
    t.append(T)
assert not np.array_equal(mmP(t[0],t[1]),mmP(t[1],t[0]))
for i in range(4):
    assert np.array_equal(mmP(t[i].T-Id,t[i]-Id),(2*Id-t[i]-t[i].T)%P)
W=(4*Id-half*sum((T+T.T for T in t)))%P
K=np.zeros((n,n),dtype=np.int64)
for i in range(4):
    G=np.kron(np.eye(len(sites),dtype=np.int64),np.kron(gam[i],np.eye(3,dtype=np.int64)))
    K=(K+half*mmP(G,t[i]-t[i].T))%P
assert np.array_equal(K.T,(-K)%P)
g5=mod(np.kron(np.eye(len(sites),dtype=np.int64),np.kron(gamma5,np.eye(3,dtype=np.int64))))
for shift in range(3):
    M=mod(np.diag(np.repeat([FF(F(rng.randrange(-4,1),13)) for _ in sites],nf)))
    D=(W+K+M)%P;H=mmP(g5,D)
    assert np.array_equal((D+D.T)%P,2*(W+M)%P)
    assert np.array_equal(H,H.T)
    assert np.array_equal(mmP(H,H),mmP(D.T,D))
print(f"PASS {len(PINS)} frozen pins, {count} exact regularized divided differences, {checks} rational noncommuting polynomial trace and weighted-HS fixtures; actual all-AP realified Wilson stencil H^2=D*D for three inhomogeneous masses.")

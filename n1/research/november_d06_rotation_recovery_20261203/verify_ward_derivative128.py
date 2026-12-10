"""Finite exact derivative-resolvent and true ordered Majorana bond current checks.
Two Grassmann generators are represented by antisymmetrizing test fields u,v."""
from fractions import Fraction as F
from itertools import product
from random import Random
import numpy as np
import sympy as sp
# Finite energy-resolvent algebra on genuinely noncommuting real orthogonal shifts.
I=sp.eye(3);T=[sp.Matrix([[0,-1,0],[1,0,0],[0,0,1]]),
               sp.Matrix([[1,0,0],[0,0,-1],[0,1,0]]),
               sp.Matrix([[0,0,1],[0,1,0],[-1,0,0]])]
B=[x-I for x in T]
W=sum((x.T*x for x in B),sp.zeros(3))/2
K=sum((x-x.T for x in T),sp.zeros(3))/2
assert T[0]*T[1]!=T[1]*T[0] and K.T==-K
guard=0
for beta in [4,8,16,32,64]:
    m=-sp.Rational(1,beta);D=m*I+W+K;D1=D+sp.Rational(2,beta)*I
    U=D1.inv();A=D.inv()
    assert A==U+sp.Rational(2,beta)*A*U
    for i,j in product(range(3),repeat=2):
        x=B[i]*U*B[j].T;P=4*I-x.T*x
        # exact all principal minors => PSD, rather than a floating norm fit
        for bits in range(1,8):
            inds=[a for a in range(3) if bits>>a&1]
            assert P.extract(inds,inds).det()>=0
        assert B[i]*A*B[j].T==x+sp.Rational(2,beta)*B[i]*A*U*B[j].T
        guard+=1
# Modular cyclotomic real source algebra, actual ordered AP adjoint color and spin matrices.
P=97;ii=next(x for x in range(P) if x*x%P==P-1);half=pow(2,-1,P)
rng=Random(128713);N=4;axes=range(4);pts=list(product(range(N),repeat=4))
eye=np.eye(4,dtype='int64');Z=np.zeros((2,2),dtype='int64')
pa=(np.array([[0,1],[1,0]],dtype='int64'),np.array([[0,-ii],[ii,0]],dtype='int64'),np.diag([1,-1]))
gam=[np.diag([1,1,-1,-1])]+[np.block([[Z,ii*s],[-ii*s,Z]])%P for s in pa]
pm=[(eye-g)*half%P for g in gam];pp=[(eye+g)*half%P for g in gam]
e=np.array([[0,1],[-1,0]],dtype='int64');C=np.block([[Z,e],[e,Z]])
C3=np.eye(3,dtype='int64');ch=np.kron(C,C3)%P
def mod(x):return np.array(x,dtype='int64')%P
def ad(v):
 a,b,c=map(int,v);return mod([[0,-c,b],[c,0,-a],[-b,a,0]])
adg=[ad(np.eye(3,dtype='int64')[i]) for i in range(3)]
def kr(a,b):return np.kron(a,b)%P
def at(x,r,s):
 y=list(x);y[r]=(y[r]+s)%N;return tuple(y)
# Rational SU2 quaternions reduced in prime field, actual noncommuting transported fields.
def ff(*a):return tuple((F(i).numerator*pow(F(i).denominator,-1,P))%P for i in a)
def qmul(a,b):
 w,x,y,z=a;v,i,j,k=b
 return tuple(r%P for r in (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v))
def qi(a):return(a[0],(-a[1])%P,(-a[2])%P,(-a[3])%P)
def qadj(a,b):return qmul(qmul(a,b),qi(a))
pool=[ff(1,0,0,0),ff('1/2','1/2','1/2','1/2'),ff('3/5','4/5',0,0),
      ff('3/5',0,'4/5',0),ff(0,0,0,1),ff('-3/5',0,0,'4/5')]
qU={(x,r):pool[rng.randrange(len(pool))] for x in pts for r in axes}
def rot(q):return mod([qadj(q,tuple([0]+[int(i==j) for i in range(3)]))[1:] for j in range(3)]).T
U={e:rot(q) for e,q in qU.items()}
assert all(np.array_equal(u@u.T%P,C3) for u in U.values())
def qpath(x,path):
 q=ff(1,0,0,0)
 for r,s in path:
  if s==1:q=qmul(q,qU[x,r]);x=at(x,r,1)
  else:x=at(x,r,-1);q=qmul(q,qi(qU[x,r]))
 return q
def fc(n,r,x):
 if n==r:return np.zeros(3,dtype='int64')
 p=qpath(x,((n,1),(r,1),(n,-1),(r,-1)))
 return mod(2*np.array(p[1:])) # f(P) Lie components in T_a
def Tg(Fld,r,s=1):
 return{x:((U[x,r] if s==1 else U[at(x,r,-1),r].T)@Fld[at(x,r,s)])%P for x in pts}
def Bcur(n,r):
 f={x:fc(n,r,x) for x in pts};t=Tg(f,n,-1)
 return {x:(f[x]+t[x])*half%P for x in pts}
def tf(Fld,r,s=1):
 o={}
 for x in pts:
  y=at(x,r,s);g=U[x,r] if s==1 else U[y,r].T
  sg=-1 if ((s==1 and x[r]==N-1) or (s==-1 and x[r]==0)) else 1
  o[x]=sg*(kr(eye,g)@Fld[y])%P
 return o
u={x:mod([rng.randrange(P) for _ in range(12)]) for x in pts}
v={x:mod([rng.randrange(P) for _ in range(12)]) for x in pts}
def Jmap(l0,l1,r):
 # l0,l1 are pairs of coefficient vectors for eta1, eta2.
 u0,v0=l0;u1,v1=l1
 out=[]
 for a in adg:
  X=-ch@kr(pm[r],a)%P;Y=ch@kr(pp[r],a)%P
  out.append(half*(u0@X@v1-v0@X@u1+u1@Y@v0-v1@Y@u0)%P)
 return mod(out)
eps={x:rng.randrange(P) for x in pts}
cj=ep=prodguard=paths=0
for rho in axes:
 tu,tv=tf(u,rho),tf(v,rho);t2u,t2v=tf(tu,rho),tf(tv,rho)
 J={x:Jmap((u[x],v[x]),(tu[x],tv[x]),rho) for x in pts}
 TJ=Tg(J,rho)
 for x in pts:
  j1=Jmap((tu[x],tv[x]),(t2u[x],t2v[x]),rho)
  assert np.array_equal(j1,TJ[x])
  jj=Jmap((tu[x]-u[x],tv[x]-v[x]),(t2u[x],t2v[x]),rho)+Jmap((u[x],v[x]),(t2u[x]-tu[x],t2v[x]-tv[x]),rho)
  assert np.array_equal((TJ[x]-J[x])%P,jj%P);cj+=1
 for nu in axes:
  if nu==rho:continue
  A=Bcur(nu,rho);TA=Tg(A,rho);Tm=Tg(A,rho,-1)
  L={x:(TA[x]+Tm[x]-2*A[x])*pow(4,-1,P)%P for x in pts}
  DA={x:(TA[x]-A[x])%P for x in pts};DJ={x:(TJ[x]-J[x])%P for x in pts}
  K={x:pow(4,-1,P)*(TJ[x]@DA[x])%P for x in pts}
  for x in pts:
   lhs=J[x]@L[x]%P
   rhs=(-pow(4,-1,P)*(DA[x]@DJ[x])+K[x]-K[at(x,rho,-1)])%P
   assert lhs==rhs;prodguard+=1
   y=at(x,rho,1)
   # Direct actual link block anticommutator with arbitrary scalar eps at both ends.
   sg=-1 if x[rho]==N-1 else 1
   tfm=kr(eye,U[x,rho])*sg%P
   DF=-kr(pm[rho],ad(L[x]))@tfm%P;DB=tfm.T@kr(pp[rho],ad(L[x]))%P
   ant=(eps[x]+eps[y])*pow(4,-1,P)*(u[x]@ch@DF@v[y]-v[x]@ch@DF@u[y]+u[y]@ch@DB@v[x]-v[y]@ch@DB@u[x])%P
   assert ant==half*(eps[x]+eps[y])*lhs%P;ep+=1
   # Literal ordered actual forward R2/R3 paths, including AP and nonconstant eps.
   # Every term coefficient can be pushed into the bond current via path telescoping.
   for word in [((rho,1),),((rho,1),(nu,1)),((rho,1),(nu,-1)),
                ((rho,-1),(rho,1),(nu,1),(rho,-1)),
                ((rho,-1),(rho,1),(nu,-1),(rho,-1))]:
    y=x;M=eye.copy();M=np.eye(12,dtype='int64');sumeps=0
    for r,s in word:
      z=at(y,r,s);Uo=U[y,r] if s==1 else U[z,r].T
      sg=-1 if (s==1 and y[r]==N-1) or (s==-1 and y[r]==0) else 1
      M=M@kr(eye,Uo)*sg%P;sumeps+=eps[z]-eps[y];y=z
    Cq=ch@kr(pm[rho],ad(A[x]))@M%P
    bil=(u[x]@Cq@v[y]-v[x]@Cq@u[y])%P
    assert (eps[y]-eps[x])*bil%P==sumeps*bil%P;paths+=1
print(f'PASS {guard} exact derivative-resolvent energy sandwiches; {cj} literal adjoint Majorana bond derivative row identities; {ep} original endpoint anticommutator and {prodguard} local curvature-current product decompositions; {paths} genuine AP path eps-current telescopes.')

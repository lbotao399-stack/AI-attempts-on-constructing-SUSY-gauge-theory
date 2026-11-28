from fractions import Fraction as F
from pathlib import Path
import math
p=Path(__file__).resolve().parent
src=(p/'native_six_rhs.py').read_text().split('for k in (0,1,2,3):')[0]
src=src.replace('raw[0,xs[:,0]==1]=np.diag([1,-1,-1])','\n if k==0:raw[0,xs[:,0]==1]=np.diag([1,-1,-1])').replace('if k==0 else','if k<=0 else').replace('if k: assert','if k>0: assert')
exec(compile(src,'<native_six_rhs>','exec'))
Q,Qt,L,Ld=model(-1)
Y=np.zeros((16,4,3,6),dtype=complex);Y[0,1,:,:3]=np.eye(3);Y[0,2,:,3:]=np.eye(3)
edge=ix((0,1,0,0));end=ix((0,2,0,0))
E=np.zeros((N,4,3,24));E[[edge,end]]=np.eye(24).reshape(2,4,3,24)
rhs=np.concatenate([E,Qt(Y)],axis=-1)
Z=[]
op=LinearOperator((N*12,N*12),matvec=lambda x:L(x.reshape(N,4,3,1)).ravel(),dtype=complex)
for b in rhs.transpose(3,0,1,2):
    x,info=bicgstab(op,b.ravel(),rtol=1e-13,atol=0,maxiter=200)
    assert info==0 and np.isfinite(x).all()
    Z.append(x.reshape(N,4,3))
Z=np.stack(Z,axis=-1)
dd=2**45
def pair(v,n=1):return tuple(np.rint(a*n).astype(np.int64) for a in (v.real,v.imag))
x=pair(Z,dd)
assert max(np.max(np.abs(v)) for v in x) < 3*dd
def ge(am,x):
    ar,ai=am;xr,xi=x
    def run(a,b):return np.einsum('ij,xjcr->xicr',a,b,optimize=False)
    return run(ar,xr)-run(ai,xi),run(ar,xi)+run(ai,xr)
# Outward integer residual on the exact physical flat lifted L.
apq=np.ones((16,81),dtype=np.int64)
for ci,c in enumerate(cp):
 for oi,o in enumerate(offs):
  if c[0]==0 and o[0]==-1:apq[ci,oi]=-1
W=[10367*z for z in x]
for d in range(4):
 for pp,de,u in [(minus[d],dest[d],ap[d]),(plus[d],prev[d],ap[d,prev[d]])]:
  val=ge(pair(pp,2),tuple(z[de]*u[:,None,None,None].astype(np.int64) for z in x))
  for j,v in enumerate(val): W[j]-=1296*v
for j,z in enumerate(x):
  sf=np.sum(apq[:,:,None,None,None]*z[ids],axis=1)
  b=np.empty_like(z);b[ids]=apq[:,:,None,None,None]*sf[:,None,:,:,:]
  W[j]+=32*b
W[0]-=288*dd*np.rint(rhs.real*9).astype(np.int64)
assert np.max(abs(rhs.real*9-np.rint(rhs.real*9)))<1e-11 and not rhs.imag.any()
res=sum(int(v)*int(v) for w in W for v in w.flat)
assert res*10**20<(2592*dd)**2
import mpmath as mp
mp.mp.dps=65
qrow=apq[0]
srccoef=tuple((qrow[:,None,None,None]*v[ids[0]]).sum(0).reshape(12,30) for v in x)
epcoef=tuple(v[[edge,end]].reshape(24,30) for v in x)
def mat(arr,R,C,s):
 return mp.matrix([[(mp.mpf(int(arr[0][i,j]))+1j*mp.mpf(int(arr[1][i,j])))/s for j in C] for i in R])
P=list(range(24));J=list(range(3,9));Rhs=list(range(24,30))
K=mat(epcoef,P,P,dd);F0=mat(epcoef,P,Rhs,dd)
H=mat(srccoef,J,P,9*dd);S0=mat(srccoef,J,Rhs,9*dd)
pol=[]; fpol=[]
def coeff(yy):
    A=mp.matrix([[1,t,t*t] for t in [0,mp.mpf(9)/25,1]])
    return mp.lu_solve(A,mp.matrix(yy))
for qa,qb in [(0,1),(mp.mpf(3)/5,mp.mpf(4)/5),(1,0)]:
    R=mp.matrix([[1,0,0],[0,1-2*qb*qb,-2*qa*qb],[0,2*qa*qb,1-2*qb*qb]])-mp.eye(3)
    Delta=mp.matrix(24)
    for s in range(4):
     for t in range(4):
      for c in range(3):
       for d in range(3):
        Delta[3*s+c,12+3*t+d]=-complex(minus[1,s,t])*R[c,d]
        Delta[12+3*s+c,3*t+d]=-complex(plus[1,s,t])*R[d,c]
    M=mp.eye(24)+Delta*K
    det=mp.det(M)
    assert abs(mp.im(det))<mp.mpf('1e-15') and mp.re(det)>0
    pf=mp.sqrt(mp.re(det))
    SS=S0-H*mp.lu_solve(M,Delta*F0[:,0])[:,0] if False else S0-H*(M**-1)*(Delta*F0)
    T=3-mp.re(sum(SS[j,j] for j in range(6)))/2
    pol.append(pf);fpol.append(pf*T)
raw=[coeff(pol),coeff(fpol)]
print('actual flat one-link native nodal Pf', [float(v) for v in pol])
print('actual flat one-link native nodal scalar T',[float(a/b) for a,b in zip(fpol,pol)])
def base(j):
   z=F(1)
   for i in range(j):z*=F(2*i+1,2*i+4)
   return z
def tilted(j,n=150):
   term=F(1);out=base(j)
   for i in range(1,n+1):
    term*=F(48**2,(2*i)*(2*i-1));out+=term*base(i+j)
   # true omitted absolute <= next unweighted positive term and geometric subsequent ratios.
   tail=term*F(48**2,(2*n+2)*(2*n+1))/(1-F(48**2,(2*n+4)*(2*n+3)))
   return out,tail
ms=[tilted(i) for i in range(5)]
norm=ms[0][0]
assert max(t for u,t in ms)/norm<F(1,10**100)
def rr(x):return F(mp.nstr(mp.re(x),45))
Pp=[rr(v) for v in raw[0]];Tp=[rr(v) for v in raw[1]]
rho=[v/norm for v,_ in ms]
def it(c,k=0):return sum(a*b for a,b in zip(c,rho[k:k+3]))
# Positivity and stability of degree-two scalar interpolation: nodal uniform errors to L1 coefficient <= 25.
nds=[F(0),F(9,25),F(1)]
def lag(i):
  j,k=[h for h in range(3) if h!=i];u,v=nds[j],nds[k]
  return [x/((nds[i]-u)*(nds[i]-v)) for x in [u*v,-u-v,F(1)]]
l1=sum(abs(w) for i in range(3) for w in lag(i))
assert l1<25
print('exact centered Cov numeric',float((it(Tp)-it(Tp,1))/it(Pp)-it(Tp)/it(Pp)*(1-it(Pp,1)/it(Pp))))
print('exact uniform-tilt scalar',float(it(Tp)/it(Pp)))
# Conservative enclosure derived from exact residual <1e-10, global flat gap .4996,
# K/F/H errors <2.01e-10; true ||M^-1||<5.01, hence relative Pf error <3e-8;
# local trace error <3e-7 from four-factor perturbation. Nodal PfT abs errors <2e-6.
assert min(pol)>mp.mpf('.8') and max(pol)<mp.mpf('1.2')
assert max(abs(v) for v in fpol)<3
# Check exact arithmetic interval of Cov with degree-polynomial remainder bounds.
erP=F(1,10**6);erT=F(5,10**5)
pp=[(it(Pp,k)-erP,it(Pp,k)+erP) for k in (0,1)]
tt=[(it(Tp,k)-erT,it(Tp,k)+erT) for k in (0,1)]
# More stable Cov(T,1-x) = (T0 P1 - T1 P0)/P0^2.
p0,p1=pp;t0,t1=tt
nb=(t0[0]*p1[0]-t1[1]*p0[1], t0[1]*p1[1]-t1[0]*p0[0])
print('cov conservative interval',float(nb[0]/p0[0]**2),float(nb[1]/p0[0]**2))

from sympy import Matrix, Rational, I as imaginary, eye, re
from math import isqrt
def exact_mat(arr,R,C,s):
 return Matrix([[(int(arr[0][i,j])+imaginary*int(arr[1][i,j]))/Rational(s) for j in C] for i in R])
active=[j for j in P if j%3]
k=exact_mat(epcoef,active,active,dd);f=exact_mat(epcoef,active,Rhs,dd)
h=exact_mat(srccoef,J,active,9*dd);s0=exact_mat(srccoef,J,Rhs,9*dd)
pc=[];tc=[]
for a,b in [(Rational(0),Rational(1)),(Rational(3,5),Rational(4,5)),(Rational(1),Rational(0))]:
 R=Matrix([[0,0,0],[0,-2*b*b,-2*a*b],[0,2*a*b,-2*b*b]])
 de=Matrix.zeros(24,24)
 for s in range(4):
  for t in range(4):
   pl=Rational(int(2*plus[1,s,t].real),2)+imaginary*Rational(int(2*plus[1,s,t].imag),2)
   mi=Rational(int(2*minus[1,s,t].real),2)+imaginary*Rational(int(2*minus[1,s,t].imag),2)
   for c in range(3):
    for d in range(3):
     de[3*s+c,12+3*t+d]=-mi*R[c,d]
     de[12+3*s+c,3*t+d]=-pl*R[d,c]
 de=de.extract(active,active)
 M=eye(16)+de*k
 z=re(M.det(method="domain-ge"))
 u,v=int(z.p),int(z.q)
 assert u>0
 pf=F(isqrt(u*10**80//v),10**40)
 A=(M.inv(method="DM")*de*f)
 SS=s0-h*A
 tv=3-re(sum(SS[j,j] for j in range(6)))/2
 T=F(int(tv.p),int(tv.q))
 pc.append(pf);tc.append(pf*T)
g=F(1295,2592);G=1/g
assert G<F(2002,1000)
ef=F(1,10**10);delta=ef*G
inv=1+2*G
invhat=inv/(1-inv*2*delta)
assert invhat<F(5004,1000)
# The exact residual after the computed rank update equals the base source residual
# minus the endpoint RHS residual times (I+Delta Khat)^-1 Delta Fhat.
trace_error=3*G*ef*(1+invhat*2*(F(1456,1000)+delta))
assert trace_error<F(1,10**8)
logf=F(16,2)*(2*inv*delta)/(1-2*inv*delta)
assert logf<F(161,10**10)
# True relative determinant discrepancy ≤ exp(2*logf)-1: use exp(x)≤1/(1-x).
rel=2*logf/(1-2*logf)
# Approx sqrt(Re det) using exact rational bracket and |sqrt(1+y)-1|≤|y|/(1+sqrt(1-|y|)).
assert min(pc)>F(8,10) and max(pc)<F(119,100)
pferr=F(12,10)*rel/(2-rel)+F(1,10**40)
assert pferr<F(2,10**8)
assert max(abs(u/v) for u,v in zip(tc,pc))+trace_error<F(21,10)
tperr=pferr*F(21,10)+F(12,10)*trace_error
assert tperr<F(6,10**8)
def lg(p):
 return [sum(v*w for v,w in zip(p,aa)) for aa in zip(*(lag(i) for i in range(3)))]
Pq,Tq=lg(pc),lg(tc)
# Max absolute Lagrange polynomials ≤ 1, 1.086, 1. Their sum <3.1 for x∈[0,1].
assert F(1,4)/(F(9,25)*F(16,25))<F(1086,1000)
erP=F(31,10)*F(2,10**8)+F(1,10**90)
erT=F(31,10)*F(6,10**8)+F(1,10**90)
P0,P1=it(Pq),it(Pq,1);T0,T1=it(Tq),it(Tq,1)
p0=(P0-erP,P0+erP);p1=(P1-erP,P1+erP);t0=(T0-erT,T0+erT);t1=(T1-erT,T1+erT)
nb=(t0[0]*p1[0]-t1[1]*p0[1], t0[1]*p1[1]-t1[0]*p0[0])
r0=min(n/d**2 for n in nb for d in p0);r1=max(n/d**2 for n in nb for d in p0)
assert F(-61,10**7)<r0<r1<F(-48,10**7)
mlo,mhi=t0[0]/p0[1],t0[1]/p0[0]
assert F(20031847,10**7)<mlo<mhi<F(20031855,10**7)
variance=(F(48,10**7)**2)*4
print('directed exact Gaussian-rational rank update Cov:',float(r0),float(r1))
print('same original one-link conditional trace mean:',float(mlo),float(mhi))
print('variance lower via v in [0,1]: >',float(variance))

assert sum(map(abs,Pq))<100 and sum(map(abs,Tq))<100
P2=it(Pq,2)
meanlo=1-p1[1]/p0[0]
m2hi=(P0-2*P1+P2+4*erP)/p0[0]
assert 0<meanlo
vhi=m2hi-meanlo**2
assert vhi<F(3,1000)
vl=(F(48,10**7)**2)/vhi
assert vl>F(768,10**11)
print('sharp tilted witness Var(1-q0^2) upper',float(vhi),'; scalar variance lower',float(vl))
# Native pure-W heatbath comparison; exact rank 8.
assert (1+2/g)**4<627

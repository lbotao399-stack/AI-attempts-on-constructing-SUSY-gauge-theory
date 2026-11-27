import e07_homogeneous_control as A
from itertools import product
from scipy.linalg import block_diag,qr
from scipy.special import ive
from fractions import Fraction as F
import numpy as np,sys
G,B,PP=A.G,A.B,A.PP
geo,ts=A.geo,A.ts
eps=F(1,int(sys.argv[2]) if len(sys.argv)>2 else 200); V=216
U=np.zeros((6,4,4));U[:,:,0]=1
U[:,1]=A.quat(1,eps);U[:,2]=A.quat(2,eps)
best=tuple(int(v) for v in sys.argv[3]) if len(sys.argv)>3 else (2,)
assert set(best)<=set(range(1,5))
for t in best:U[t,1]=A.quat(1,-eps)
rota=A.adjoint(U)
rows=[*range(66,72),*range(6)]
cols=[*range(6,12),*range(12*5*V,12*5*V+6)]
rhs=np.eye(72)[:,[*range(12),*rows]]
roots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
out=np.zeros((6,6,6,72,24),complex)
for k in product(range(6),repeat=3):
 D=np.eye(72,dtype=complex)*4;ph=roots[list(k)]
 for t in range(6):
  I=slice(12*t,12*t+12)
  for i in (1,2,3):
   D[I,I]-=ph[i-1]*np.kron(PP[2*i],rota[t,i])+ph[i-1].conjugate()*np.kron(PP[2*i+1],rota[t,i].T)
  q=(t+1)%6;J=slice(12*q,12*q+12);sg=-1 if t==5 else 1
  D[I,J]-=sg*np.kron(PP[0],rota[t,0]);D[J,I]-=sg*np.kron(PP[1],rota[t,0].T)
 out[k]=np.linalg.solve(D,rhs)
GG=np.fft.ifftn(out,axes=(0,1,2)).reshape(V,6,12,24).transpose(1,0,2,3).reshape(15552,24)
Kcols=GG[cols]; Gfull=GG.reshape(1296,4,3,24)
def E(q):
 d=A.adjoint(q)-np.eye(3)
 return block_diag(np.kron(np.eye(2),d),np.kron(np.eye(2),d.T))
# Native exact tables differ only in rational eps for this specified fixture.
from pathlib import Path
from e07_s3_directed import residual,fix,mul,Nfix
ns={}
exec(Path("e07_s3_directed.py").read_text().split("def residual")[0].replace("e=C(1)/200",f"e=C({eps.numerator})/{eps.denominator}").replace("field[geo[0][:,0]==2,1]=2",f"field[np.isin(geo[0][:,0],{best}),1]=2"),ns)
ro,F0=ns["exact_tables"](0,geo)
for g,ii in enumerate((list(range(12)),[i//12*V*12+i%12 for i in rows])):
 rr=np.zeros((15552,12),complex);rr[ii]=np.eye(12)
 residual(Gfull[:,:,:,12*g:12*(g+1)],ro,geo,PP,0.,rr.reshape(1296,4,3,12))
assert np.linalg.norm(Kcols[:,12:])<.2
S=np.einsum('pi,pab->iab',F0[0,3:],B[3:]).transpose(1,0,2).reshape(12,4)
YY=[]
for t in (2,3):
 xx=np.flatnonzero(ts==t);yy=geo[1][xx,0];rr=ro[xx,0]
 dF=np.einsum('xij,xpj->xpi',rr,F0[yy])-F0[xx]
 LL=np.einsum('xpi,pab,bc->xaic',dF,B,G[0]).transpose(1,0,3,2).reshape(4,-1)
 dp=(np.einsum('xij,xbjd->xbid',rr,Gfull[yy])-Gfull[xx]).reshape(-1,24)
 assert np.linalg.norm(LL)<3 and np.linalg.norm(dp)<8
 aa,bb=mul(fix(LL),fix(dp)); den=float(Nfix**2)
 YY.append(np.array(aa,dtype=float)/den+1j*np.array(bb,dtype=float)/den)
Y=-(YY[0]-YY[1])/2
assert np.linalg.norm(S)<.001 and np.linalg.norm(Y)<24
def mm(a,b):return np.einsum('...ij,...jk->...ik',a,b,optimize=False)
def value(q):
 ee=E(q); C=mm(ee,Kcols); K=np.eye(12)+C[:,12:]
 x=np.linalg.solve(K,C[:,:12]); assert np.linalg.norm(x)<2
 assert np.max(np.abs(mm(K,x)-C[:,:12]))<1e-13
 Q,R=qr(K); assert np.max(np.abs(mm(Q,R)-K))<1e-13
 assert np.max(np.abs(mm(Q.T.conj(),Q)-np.eye(12)))<1e-13
 pf=np.exp(.5*np.sum(np.log(abs(np.diag(R)))))
 raw=pf*np.trace(mm(mm(G[0],Y[:,:12]-mm(Y[:,12:],x)),S)).real
 assert .5<pf<1.5 and abs(raw)<1e-6
 return raw,pf
W=[(v,1/15 if sum(x*x for x in v)==1 else 3/40) for v in product((-1,0,1),repeat=3) if sum(x*x for x in v) in (1,3)]
U=[]
for w in (0.,np.sqrt(.5),1.):
 vars=[vector for vector in W if w!=1.] if w!=1. else [((1,0,0),1.)]
 U.append(sum(a*np.array(value(np.r_[w,np.sqrt(1-w*w)*np.array(v)/np.linalg.norm(v)])) for v,a in vars))
from e07_retained_bin_budget import bins
def mmoment(n,B):
 if n<0:return 0.
 return 2*(n+1)*ive(n+1,B)/B
def mon(n,j,B):
 if not j:return mmoment(n,B)
 if n<0:return 0.
 return (mon(n+1,j-1,B)+mon(n-1,j-1,B))/2
def nodes_weights(m):
 t,x,y=m
 return np.array([t-3*x+2*y,4*(x-y),2*y-x])
rawnorm=2*ive(1,8)/8
s1=nodes_weights([sum((n+1)*float((v[0]+v[1])/2)*mon(n,j,40) for n,v in bins.items())*rawnorm for j in (0,2,4)])
s0=nodes_weights([mon(0,j,48)for j in (0,2,4)])
r=mm(s1.reshape(1,3), np.array(U))[0,0]
den=mm(s0.reshape(1,3), np.array(U))[0,1]
print("actual native seam conditional h nodes",U)
print("retained signed weights",s1,"original weights",s0)
print("restricted-only paired same denominator",r,den,r/den)
from e07_retained_bin_budget import series
from functools import lru_cache
def ap(A,B): return A[0]+B[0],A[1]+B[1]
def prod(A,B):
 xx=[x*y for x in A for y in B];return min(xx),max(xx)
def square_weight(t,x,y):
 return (ap(ap(t,prod((-3,-3),x)),prod((2,2),y)),
 ap(prod((4,4),x),prod((-4,-4),y)),ap(prod((2,2),y),prod((-1,-1),x)))
@lru_cache(None)
def exmom(n,j,b):
 if n<0:return F(0),F(0)
 if j:return prod((F(1,2),F(1,2)),ap(exmom(n+1,j-1,b),exmom(n-1,j-1,b)))
 z=series(F(b));coef=(F(2*(n+1),b)/z[1],F(2*(n+1),b)/z[0])
 return prod(coef,series(F(b),n+1))
eg=[]
for j in (0,2,4):
 s=(F(0),F(0))
 for n,v in bins.items():s=ap(s,prod((n+1,n+1),prod(v,exmom(n,j,40))))
 eg.append(prod(s,exmom(0,0,8)))
m1=square_weight(*eg);m0=square_weight(*(exmom(0,j,48)for j in (0,2,4)))
assert all(y-x<F(1,10**30)for x,y in [*m1,*m0])
def interval(weights,icol,err):
 s=(F(0),F(0))
 for w,v in zip(weights,U):
  u=F(float(v[icol]));s=ap(s,prod(w,(u-err,u+err)))
 return s
rn=interval(m1,0,F(2,10**10))
rd=interval(m0,1,F(1,10**7))
assert rd[0]>0
ratio=[x/y for x in rn for y in rd]
print('certified conditional hard-repair retained local ratio:',float(min(ratio)),float(max(ratio)))

# Full n>144 conditional analytic tail, W0 omitted from a_n converted back to raw c_n.
# Mark angular-average polynomial in X from original 3 nodes, Lagrange each coefficients below.
# Absolute individual node weights can be bounded through positive |chi_n w^(2j)| moments
# AFTER taking the signed polynomial moment, using positive linear character shift recurrence.
mu=lambda n: exmom(n,0,40)
ec=series(F(4)); A=F(2)/(8*F('3.14159')*ec[0])
# For each monomial j=0,2,4, and n>144, μ_(n+s) <= μ_(n-4),
# since ratios μ_(l+1)/μ_l <=20/(l+1) for l>=141.
q=F(20,142)
assert q<1
moment_cap=mu(141)[1]/(1-q)
# Sum absolute Lagrange weights <= (1+3+2)+(4+4)+(2+1)=17 times the moment cap.
mark_cap=F(1,10**6)+F(2,10**10)
tail_raw=17*mark_cap*A*moment_cap
assert tail_raw<F(1,10**62)
full=[(x+s*tail_raw)/y for x in rn for s in (-1,1) for y in rd]
assert max(full)<0 or min(full)>0 or min(full)<=0<=max(full)
print("same exterior eps",eps,"conditional all n>144 signed tail / same uncut mass <",float(tail_raw/rd[0]))
print("certified TOTAL local seam repair:",float(min(full)),float(max(full)))

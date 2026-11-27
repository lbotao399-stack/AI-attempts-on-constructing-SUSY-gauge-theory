import e07_homogeneous_control as A
from fractions import Fraction as F
from itertools import product
import numpy as np,sys
from scipy.linalg import qr,block_diag
from scipy.optimize import linprog
from pathlib import Path
from decimal import Decimal as D,localcontext
from math import factorial
from e07_s3_directed import residual,fix,mul,Nfix
from wilson_gauge import curvature,staple
G,B,PP=A.G,A.B,A.PP
geo,ts=A.geo,A.ts
V=216; eps=F(1,200)
best=tuple(map(int,sys.argv[2])) if len(sys.argv)>2 else (2,)
U=np.zeros((6,4,4));U[:,:,0]=1; U[:,1]=A.quat(1,eps);U[:,2]=A.quat(2,eps)
for t in best:U[t,1]=A.quat(1,-eps)
R=A.adjoint(U)
f0=5*V;f1=f0+36
u0=2*V;u1=u0+1; r0=4*V+3*36;r1=r0+1
cols=np.r_[np.arange(12),np.arange(12*u0,12*u0+12),np.arange(12*u1,12*u1+12),np.arange(12*f0+6,12*f0+12),np.arange(6),np.arange(12*r0,12*r0+12),np.arange(12*r1,12*r1+12),np.arange(12*f0,12*f0+12),np.arange(12*f1,12*f1+12)]
rhs=np.eye(72)[:,np.r_[np.arange(12),(cols[12:]//(V*12))*12+cols[12:]%12]]
roots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
out=np.zeros((6,6,6,72,96),complex)
def mm(a,b):return np.einsum("...ij,...jk->...ik",a,b,optimize=False)
for k in product(range(6),repeat=3):
 mat=np.eye(72,dtype=complex)*4; ph=roots[list(k)]
 for t in range(6):
  I=slice(12*t,12*t+12)
  for a in (1,2,3):
   mat[I,I]-=ph[a-1]*np.kron(PP[2*a],R[t,a])+ph[a-1].conjugate()*np.kron(PP[2*a+1],R[t,a].T)
  q=(t+1)%6;J=slice(12*q,12*q+12);sg=-1 if t==5 else 1
  mat[I,J]-=sg*np.kron(PP[0],R[t,0]);mat[J,I]-=sg*np.kron(PP[1],R[t,0].T)
 out[k]=np.linalg.solve(mat,rhs)*np.r_[np.ones(24),np.repeat(roots[k[2]].conjugate(),12),np.ones(12),np.repeat(roots[k[0]*3%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.ones(12),np.repeat(roots[k[0]].conjugate(),12)]
base=np.fft.ifftn(out,axes=(0,1,2)).reshape(V,6,12,96).transpose(1,0,2,3).reshape(15552,96)
def E(axis,d):
 e=np.zeros((24,24),complex)
 e[:12,12:]=-np.kron(PP[2*axis],d)
 e[12:,:12]=-np.kron(PP[2*axis+1],d.T)
 return e
def upd(A,B,E):
 return np.linalg.solve(np.eye(len(E))+mm(E,A),mm(E,B))
t5=E(1,A.adjoint(A.quat(1,-eps))-A.adjoint(A.quat(1,eps)))
H=base[:,:72]-mm(base[:,72:],upd(base[cols[72:],72:],base[cols[72:],:72],t5))
Z=H[np.r_[cols[12:36],np.arange(6,12),np.arange(12*f0,12*f0+6),cols[48:72]]]
Hh=H.reshape(1296,4,3,72)
ns={}
exec(Path("e07_s3_directed.py").read_text().split("def residual")[0].replace("geo[0][:,0]==2",f"np.isin(geo[0][:,0],{best})").replace("nxt,prv=geo[1:];",f"field[{f0},1]=2; nxt,prv=geo[1:];"),ns)
ro,F0=ns["exact_tables"](0,geo)
for k in range(6):
 rr=np.zeros((15552,12),complex);rr[cols[12*k:12*k+12]]=np.eye(12)
 residual(Hh[...,12*k:12*k+12],ro,geo,PP,0.,rr.reshape(1296,4,3,12))
zmax=np.linalg.norm(Z[:,12:],ord=2);print("support spectral norm",zmax)
assert np.linalg.norm(Z[:,12:],ord=1)<.32 and np.linalg.norm(Z[:,12:],ord=np.inf)<.32
uu=U[ts].copy(); uu[f0,1]=A.quat(1,-eps)
sp=staple(uu,geo[1],geo[2],np.array([u0]),3)[0]
assert np.max(np.abs(sp-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([r0]),3)[0]-[6,0,0,0]))<1e-15
S=np.einsum('pi,pab->iab',F0[0,3:],B[3:]).transpose(1,0,2).reshape(12,4)
assert np.linalg.norm(S)<.001
xx=[np.flatnonzero(ts==j) for j in (2,3)]
yy=[geo[1][x,0] for x in xx]
def source(q,r=np.eye(4)[0]):
 f=uu.copy();f[u0,3]=q;f[r0,3]=r
 flds,_=curvature(f,geo)
 assert np.max(np.abs(flds[0]-F0[0]))<1e-13
 rows=[]
 for a,b in zip(xx,yy):
  DF=flds[b]-flds[a]  # all involved temporal links unperturbed identity
  LL=np.einsum('xpi,pab,bc->xaic',DF,B,G[0]).transpose(1,0,3,2).reshape(4,-1)
  dp=(Hh[b]-Hh[a]).reshape(-1,72)
  assert np.linalg.norm(LL)<12 and np.linalg.norm(dp)<10
  h,i=mul(fix(LL),fix(dp)); rows.append((np.array(h,dtype=float)+1j*np.array(i,dtype=float))/float(Nfix**2))
 return -(rows[0]-rows[1])/2
E4=np.eye(4)
yp=source(E4[0]);yn=source(-E4[0]);yc=(yp+yn)/2
yl=np.stack([(yp-yn)/2,*[source(E4[i])-yc for i in range(1,4)]])
for q in (np.array([0.5,.5,.5,.5]),np.array([.6,.8,0.,0.])):
 assert np.max(np.abs(source(q)-yc-np.einsum("i,ijk->jk",q,yl)))<1e-13
r=np.array([.6,0.,.8,0.])
er=E(3,A.adjoint(r)-np.eye(3))
LL=[]
for pspin in (PP[6],PP[7]):
 ev,VV=np.linalg.eigh(pspin)
 VS=VV[:,ev>.5]; assert VS.shape==(4,2) and np.max(np.abs(mm(pspin,VS)-VS))<1e-14
 LL.append(np.kron(VS,np.eye(3)[:,[0,2]]))
Lr=block_diag(*LL)
Hr=mm(Lr.conj().T,er)
assert np.max(np.abs(mm(Lr,Hr)-er))<1e-14

yr=source(E4[0],r)-yp
test=np.array([.5,.5,.5,.5])
assert np.max(np.abs(source(test,r)-(yc+np.einsum('i,ijk->jk',test,yl)+yr)))<1e-13
card=np.zeros(9)
Cr=mm(er,Z[36:,12:48]); Fr=np.eye(24)+mm(er,Z[36:,48:]); z0=mm(er,Z[36:,:12])
x0=np.linalg.solve(Fr,z0)
sc=lambda y: np.trace(mm(mm(G[0],y),S)).real
def qdet(k):
 a,b=qr(k)
 assert np.max(np.abs(mm(a,b)-k))<2e-13 and np.max(np.abs(mm(a.T.conj(),a)-np.eye(len(k))))<2e-13
 assert np.max(np.abs(a))<2 and np.max(np.abs(b))<3
 return np.exp(.5*np.sum(np.log(abs(np.diag(b)))))
f0det=qdet(Fr)
def val(p,q,y,verify=False):
 d=A.adjoint(q)-np.eye(3)
 eq=block_diag(E(3,A.adjoint(p)-np.eye(3)),np.kron(np.eye(2),d),np.kron(np.eye(2),d.T))
 A0=np.eye(36)+mm(eq,Z[:36,12:48]); B=mm(eq,Z[:36,48:]); y0=mm(eq,Z[:36,:12])
 joined=np.linalg.solve(A0,np.c_[y0,B])
 xa,ab=joined[:,:12],joined[:,12:]
 F0=Fr-mm(Cr,ab)
 xr=np.linalg.solve(F0,z0-mm(Cr,xa))
 fullxa=xa-mm(ab,xr)
 pm=qdet(A0); rs=qdet(F0); measure=pm*rs
 ya,ys=y[:,12:48],y[:,48:]
 full=sc(y[:,:12]-mm(ya,fullxa)-mm(ys,xr))
 separated=sc(y[:,:12]-mm(ya,xa)-mm(ys,x0))
 delta_mark=sc(yr[:,:12]-mm(yr[:,12:48],fullxa)-mm(yr[:,48:],xr))
 eta=mm(np.linalg.solve(Fr,Cr),ab)
 # certified with sums, because absolute row/col sums majorize spectral norm.
 en=np.sqrt(np.linalg.norm(eta,1)*np.linalg.norm(eta,np.inf))
 circ=abs(rs-f0det)
 card[:]=np.maximum(card,[en,np.linalg.norm(xa),np.linalg.norm(xr),np.linalg.norm(y),circ,abs(full-separated),abs(delta_mark),np.linalg.norm(fullxa),np.linalg.norm(yr)])
 assert en<.1 and np.max(np.abs(mm(A0,joined)-np.c_[y0,B]))<2e-13
 assert np.max(np.abs(mm(F0,xr)-z0+mm(Cr,xa)))<2e-13
 assert np.max(np.abs(mm(A0,fullxa)+mm(B,xr)-y0))<4e-13
 assert np.max(np.abs(mm(Cr,fullxa)+mm(Fr,xr)-z0))<4e-13
 if verify:
  k=np.block([[A0,B],[Cr,Fr]])
  x=np.linalg.solve(k,np.r_[y0,z0])
  direct=qdet(k); assert abs(direct-measure)<5e-13 and np.linalg.norm(x-np.r_[fullxa,xr])<1e-12
  small=np.eye(8)+mm(mm(Hr,Z[36:,48:]-mm(Z[36:,12:48],ab)),Lr)
  smrhs=mm(Hr,Z[36:,:12]-mm(Z[36:,12:48],xa))
  xxr=mm(Lr,np.linalg.solve(small,smrhs))
  assert np.linalg.norm(xxr-xr)<1e-12 and abs(pm*qdet(small)-direct)<5e-13
  print('direct vs ordered checks: eta, Pf, gauge direct delta, connector source delta',en,measure,delta_mark,full-separated)
 delta_sep_mark=sc(yr[:,:12]-mm(yr[:,12:48],xa)-mm(yr[:,48:],x0))
 return full*measure, measure, pm*f0det*separated, pm*f0det, delta_mark*measure,delta_sep_mark*pm*f0det
for pp,qq in ((E4[0],E4[0]),(test,E4[2]),(np.array([.6,0.,.8,0.]),np.array([.6,.8,0.,0.]))):
 val(pp,qq,yc+np.einsum('i,ijk->jk',pp,yl)+yr,True)
with localcontext() as ctx:
 ctx.prec=75
 def hm(n):
  k=n+1;t=D(24)**k/D(factorial(k));s=t
  for j in range(1,201):
   t*=D(24)**2/(j*(j+k));s+=t
  assert abs(t)<D('1e-175')
  return D(2*k)*D(-48).exp()*s/D(48)
 h=[hm(n)for n in range(6)]
 def m(n,k):
  if n<0:return D(0)
  return h[n] if k==0 else (m(n+1,k-1)+m(n-1,k-1))/2
 moments=list(map(F,[m(0,k)/h[0]for k in range(6)]))
print("raw I moments", list(map(float,h)), list(map(float,moments)))

cand=[F(j,256)for j in range(-256,257)]
pows=np.array([[float(((1-x)*16)**j)for x in cand]for j in range(6)])
lp=linprog(np.arange(len(cand))*0.+np.array([float(x**6)for x in cand]),A_eq=pows,b_eq=[float(sum(F(16)**j*F((-1)**k)*F(__import__('math').comb(j,k))*moments[k]for k in range(j+1)))for j in range(6)],bounds=(0,None),method="highs")
assert lp.success
nodes=[cand[k]for k in np.flatnonzero(lp.x>1e-9)]
assert len(nodes)==6
K=[[x**j for j in range(6)]+[F(i==k)for k in range(6)]for i,x in enumerate(nodes)]
for i in range(6):
 j=next(j for j in range(i,6)if K[j][i]);K[i],K[j]=K[j],K[i];c=K[i][i];K[i]=[v/c for v in K[i]]
 for j in range(6):
  if j!=i:c=K[j][i];K[j]=[v-c*w for v,w in zip(K[j],K[i])]
weights=[sum(m*r[6+j]for m,r in zip(moments,K))for j in range(6)]
sizes=[sum(abs(r[6+j])for r in K)for j in range(6)]
assert F(".9689")<moments[1]<F(".9690")
assert all(w>F('1e-60')*z for w,z in zip(weights,sizes));assert sum(weights)==1
print("radial nodes/weights",[(str(x),float(w))for x,w in zip(nodes,weights)])
atoms=[(v,F(1,15) if sum(x*x for x in v)==1 else F(3,40))for v in product((-1,0,1),repeat=3)if sum(x*x for x in v)in(1,3)]

# Distinct positive p rule and common signed/positive q rules.
pnodes=[(np.r_[float(x), np.array(d)*np.sqrt(float(1-x*x)/sum(y*y for y in d))], w*a) for x,w in zip(nodes,weights)for d,a in atoms]
atoms=[(0,0),(2,0),(1,1),(0,2),(4,0),(3,1),(2,2),(1,3),(0,4)]
from e07_retained_bin_budget import bins,series
from math import factorial,comb
from decimal import Decimal as D,localcontext
from functools import lru_cache
cc=(1-eps*eps)/(1+eps*eps);ss=2*eps/(1+eps*eps)
# Rational, literal native AP exterior Wilson link words for six temporal plaquettes reading q.
ac=8*(4+cc*cc-ss*ss); ad=-16*cc*ss
assert ac*ac+ad*ad<1600
def Df(q):return D(q.numerator)/D(q.denominator)
with localcontext() as ctx:
 ctx.prec=70
 @lru_cache(None)
 def hm(n,bb,shift):
  if n<0:return D(0)
  x=Df(bb); k=n+1; t=(x/2)**k/D(factorial(k)); s=t
  for j in range(1,201):t*=x*x/(4*j*(j+k));s+=t
  assert abs(t)<D('1e-170')
  return 2*D(k)/x*D(-shift).exp()*s
 @lru_cache(None)
 def mmom(n,j,bb,shift):
  if n<0:return D(0)
  if not j:return hm(n,bb,shift)
  return (mmom(n+1,j-1,bb,shift)+mmom(n-1,j-1,bb,shift))/2
 w0=hm(0,F(8),8)
 @lru_cache(None)
 def xx(k,tag):
  if not tag:return mmom(0,k,ac+8,48)
  return w0*sum(D(n+1)*Df(sum(v)/2)*mmom(n,k,ac,40)for n,v in bins.items())
 def moments(i,j,tag):
  ans=D(0); coeff=D(1)
  for k in range(19):
   if not (k+j)%2:
    m=(k+j)//2
    ans+=coeff*sum((-1)**s*D(comb(m,s))*xx(i+2*s,tag)for s in range(m+1))/(2*m+1)
   coeff*=Df(ad)/(k+1)
  return ans
 # Actual nonaxial transverse Taylor uniform remainder; includes E_raw L1 <1 and e^(a0-shift)<=1.
 assert F(2)*F('0.321')**19/factorial(19)<F(1,10**26)
 # Decimal roundoff enclosure <1e-40 at 70 digits; omitted Wilson Bessel 200+ tail <1e-170 in code.
 # Tail common moment enclosure uses E tail harmonic band; this coarse 1e-26 covers all.
 mt=[[moments(i,j,tag)for i,j in atoms]for tag in (1,0)]
# LP proposes a deterministic degree-4 rule minimizing total variation;
# all used weights are then certified by exact rational moment Vandermonde.
from scipy.optimize import linprog
qcand=[(F(i,8),F(j,8))for i in range(9)for j in range(-8,9)if i*i+j*j<=64]
P=np.array([[float(x**i*y**j)for x,y in qcand]for i,j in atoms])
fac=F(1,10**5); vec=np.array([float(F(m)/fac)for m in mt[0]])
lp=linprog(np.ones(2*len(qcand)),A_eq=np.c_[P,-P],b_eq=vec,bounds=(0,None),method="highs")
assert lp.success
used=np.flatnonzero(abs(lp.x[:len(qcand)]-lp.x[len(qcand):])>1e-8)
print('proposed nodes',[(str(qcand[i][0]),str(qcand[i][1]))for i in used])
assert len(used)==9
A2=[[qcand[k][0]**i*qcand[k][1]**j for i,j in atoms]+[F(a==b)for b in range(9)] for a,k in enumerate(used)]
for i in range(9):
 j=next(j for j in range(i,9)if A2[j][i]);A2[i],A2[j]=A2[j],A2[i];z=A2[i][i];A2[i]=[x/z for x in A2[i]]
 for j in range(9):
  if j!=i:z=A2[j][i];A2[j]=[x-z*y for x,y in zip(A2[j],A2[i])]

pmix=[]
for p,w in pnodes: pmix.append((p,float(w),yc+np.einsum('i,ijk->jk',p,yl)+yr))
qerror=F(2,10**26)
totals=np.zeros(6); mass=[0.,0.]
for k,i in enumerate(used):
 x,y=qcand[i]; r=np.sqrt(float(1-x*x-y*y))
 qm=[]
 for tag in (0,1):
  w=sum(F(m)*row[9+k] for m,row in zip(mt[tag],A2)); e=qerror*sum(abs(row[9+k])for row in A2)
  qm.append(float(w)); mass[tag]+=float(abs(w)+e)
 for j in range(8):
  h=np.pi*j/4
  q=np.array([x,y,r*np.cos(h),r*np.sin(h)],dtype=float)
  for p,pw,py in pmix:
   v=val(p,q,py)
   totals+=np.array(v)*np.array(qm)[[0,1,0,1,0,0]]*pw/8
print('joint normalized raw means Q Pf',totals,'ratio',totals[0]/totals[1],'signed/positive TV',mass,'max native X,Y,R',card)
print("pp/pq/qp/qq Frobenius", [float(np.linalg.norm(Z[i,j])) for i in (slice(0,24),slice(24,None)) for j in (slice(12,36),slice(36,None))])

assert card[0]<1.26e-4 and card[1]<.98 and card[2]<.012 and card[3]<.24 and card[7]<.99 and card[8]<.16
rrnorm=lambda a: np.sqrt(np.linalg.norm(a,1)*np.linalg.norm(a,np.inf))
ccnorm=[rrnorm(Z[:36,48:]),rrnorm(Z[36:,12:48])]
print("actual certified runtime spectral majorants cross",ccnorm,"all-unit eta majorant",4*2.78**2*np.prod(np.array(ccnorm)+1e-8))

nerr=2e-10*mass[0]+1e-18; derr=2e-7*mass[1]+1e-16
lo,hi=totals[0]-nerr,totals[0]+nerr
dl,dh=totals[1]-derr,totals[1]+derr
print('directed r-conditioned ratio',lo/dl,hi/dh,'sep_ratio',totals[2]/totals[3], 'gauge-pulled direct mark / Z',totals[4]/totals[1])
assert hi<0<dl

sep=[(totals[2]+s*nerr)/(totals[3]+t*derr) for s,t in product((-1,1),repeat=2)]
mark=(abs(totals[4])+ nerr)/dl
print("directed separated control",min(sep),max(sep),"clover-only normalized abs cap",mark,"max norm data",card)

print("directed no-connector clover-only cap",(abs(totals[5])+nerr)/(totals[3]-derr), "clover-only center",totals[5]/totals[3])

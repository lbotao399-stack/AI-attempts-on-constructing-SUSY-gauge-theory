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
u0=2*V;u1=u0+1; r0=4*V+3*36;r1=r0+1; s0=3*36+3*6+3;s1=s0+1; t0=3*36+3*6;t1=t0+1; v00=3*36+3;v11=v00+1; v7=3*6+3;v8=v7+1
cols=np.r_[np.arange(12),np.arange(12*u0,12*u0+12),np.arange(12*u1,12*u1+12),np.arange(12*f0+6,12*f0+12),np.arange(6),np.arange(12*r0,12*r0+12),np.arange(12*r1,12*r1+12),np.arange(12*s0,12*s0+12),np.arange(12*s1,12*s1+12),np.arange(12*t0,12*t0+12),np.arange(12*t1,12*t1+12),np.arange(12*v00,12*v00+12),np.arange(12*v11,12*v11+12),np.arange(12*v7,12*v7+12),np.arange(12*v8,12*v8+12),np.arange(12*f0,12*f0+12),np.arange(12*f1,12*f1+12)]
rhs=np.eye(72)[:,np.r_[np.arange(12),(cols[12:]//(V*12))*12+cols[12:]%12]]
roots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
out=np.zeros((6,6,6,72,192),complex)
def mm(a,b):return np.einsum("...ij,...jk->...ik",a,b,optimize=False)
for k in product(range(6),repeat=3):
 mat=np.eye(72,dtype=complex)*4; ph=roots[list(k)]
 for t in range(6):
  I=slice(12*t,12*t+12)
  for a in (1,2,3):
   mat[I,I]-=ph[a-1]*np.kron(PP[2*a],R[t,a])+ph[a-1].conjugate()*np.kron(PP[2*a+1],R[t,a].T)
  q=(t+1)%6;J=slice(12*q,12*q+12);sg=-1 if t==5 else 1
  mat[I,J]-=sg*np.kron(PP[0],R[t,0]);mat[J,I]-=sg*np.kron(PP[1],R[t,0].T)
 out[k]=np.linalg.solve(mat,rhs)*np.r_[np.ones(24),np.repeat(roots[k[2]].conjugate(),12),np.ones(12),np.repeat(roots[k[0]*3%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[(sum(k)*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[((k[0]+k[1])*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[((k[0]+k[2])*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[((k[1]+k[2])*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.ones(12),np.repeat(roots[k[0]].conjugate(),12)]
base=np.fft.ifftn(out,axes=(0,1,2)).reshape(V,6,12,192).transpose(1,0,2,3).reshape(15552,192)
def E(axis,d):
 e=np.zeros((24,24),complex)
 e[:12,12:]=-np.kron(PP[2*axis],d)
 e[12:,:12]=-np.kron(PP[2*axis+1],d.T)
 return e
def upd(A,B,E):
 return np.linalg.solve(np.eye(len(E))+mm(E,A),mm(E,B))
t5=E(1,A.adjoint(A.quat(1,-eps))-A.adjoint(A.quat(1,eps)))
H=base[:,:168]-mm(base[:,168:],upd(base[cols[168:],168:],base[cols[168:],:168],t5))
Z=H[np.r_[cols[12:36],np.arange(6,12),np.arange(12*f0,12*f0+6),cols[48:168]]]
Hh=H.reshape(1296,4,3,168)
ns={}
exec(Path("e07_s3_directed.py").read_text().split("def residual")[0].replace("geo[0][:,0]==2",f"np.isin(geo[0][:,0],{best})").replace("nxt,prv=geo[1:];",f"field[{f0},1]=2; nxt,prv=geo[1:];"),ns)
ro,F0=ns["exact_tables"](0,geo)
for k in range(14):
 rr=np.zeros((15552,12),complex);rr[cols[12*k:12*k+12]]=np.eye(12)
 residual(Hh[...,12*k:12*k+12],ro,geo,PP,0.,rr.reshape(1296,4,3,12))
zmax=np.linalg.norm(Z[:,12:],ord=2);print("support spectral norm",zmax)
print("support row col",np.linalg.norm(Z[:,12:],ord=1),np.linalg.norm(Z[:,12:],ord=np.inf))
assert np.linalg.norm(Z[:,12:],ord=1)<.35 and np.linalg.norm(Z[:,12:],ord=np.inf)<.35
uu=U[ts].copy(); uu[f0,1]=A.quat(1,-eps)
sp=staple(uu,geo[1],geo[2],np.array([u0]),3)[0]
assert np.max(np.abs(sp-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([r0]),3)[0]-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([s0]),3)[0]-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([t0]),3)[0]-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([v00]),3)[0]-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([v7]),3)[0]-[6,0,0,0]))<1e-15
S=np.einsum('pi,pab->iab',F0[0,3:],B[3:]).transpose(1,0,2).reshape(12,4)
assert np.linalg.norm(S)<.001
srcxx=[np.flatnonzero(ts==j) for j in (2,3)]
yy=[geo[1][x,0] for x in srcxx]
def source(q,r=np.eye(4)[0]):
 f=uu.copy();f[u0,3]=q;f[r0,3]=r
 flds,_=curvature(f,geo)
 assert np.max(np.abs(flds[0]-F0[0]))<1e-13
 rows=[]
 for a,b in zip(srcxx,yy):
  DF=flds[b]-flds[a]  # all involved temporal links unperturbed identity
  LL=np.einsum('xpi,pab,bc->xaic',DF,B,G[0]).transpose(1,0,3,2).reshape(4,-1)
  dp=(Hh[b]-Hh[a]).reshape(-1,168)
  assert np.linalg.norm(LL)<12 and np.linalg.norm(dp)<10
  h,i=mul(fix(LL),fix(dp)); rows.append((np.array(h,dtype=float)+1j*np.array(i,dtype=float))/float(Nfix**2))
 return -(rows[0]-rows[1])/2
E4=np.eye(4)
yp=source(E4[0]);yn=source(-E4[0]);yc=(yp+yn)/2
yl=np.stack([(yp-yn)/2,*[source(E4[i])-yc for i in range(1,4)]])
for q in (np.array([0.5,.5,.5,.5]),np.array([.6,.8,0.,0.])):
 assert np.max(np.abs(source(q)-yc-np.einsum("i,ijk->jk",q,yl)))<1e-13
with localcontext() as ctx:
 ctx.prec=75
 def hm(n):
  k=n+1;t=D(24)**k/D(factorial(k));s=t
  for j in range(1,201):
   t*=D(24)**2/(j*(j+k));s+=t
  assert abs(t)<D('1e-175')
  return D(2*k)*D(-48).exp()*s/D(48)
 h=[hm(n)for n in range(8)]
 def m(n,k):
  if n<0:return D(0)
  return h[n] if k==0 else (m(n+1,k-1)+m(n-1,k-1))/2
 four_ref=list(map(F,[m(0,k)/h[0]for k in range(8)])); moments=four_ref[:6]
print("raw I moments", list(map(float,h)), list(map(float,moments)))

# Six moment intervals -> three nearly exact rational Gaussian nodes, with an exact residual check.
from math import comb
def fsolve(A,b):
 r=[list(row)+[z]for row,z in zip(A,b)]; n=len(b)
 for i in range(n):
  j=next(j for j in range(i,n)if r[j][i]);r[i],r[j]=r[j],r[i]
  zz=r[i][i];r[i]=[u/zz for u in r[i]]
  for j in range(n):
   if j!=i:zz=r[j][i];r[j]=[u-zz*v for u,v in zip(r[j],r[i])]
 return [row[-1]for row in r]
bare_cap=1.
if len(sys.argv)>3:
 cutoff=F(sys.argv[3]); b=1-cutoff
 assert b==F(3,50)
 sq=[F(1)]; ex=[F(1)]
 for j in range(42):sq.append(sq[-1]*(F(1,2)-j)*(-b/2)/(j+1))
 for j in range(80):ex.append(ex[-1]*(-48*b)/(j+1))
 # z^2=t/b; fold z powers against dz, exactly.
 coeff=[F(0)]*(len(sq)+len(ex)-1)
 for i,u in enumerate(sq):
  for j,v in enumerate(ex):coeff[i+j]+=u*v
 ck=[sum(c*F(comb(k,j))*(-b)**j/(3+2*(i+j))for i,c in enumerate(coeff)for j in range(k+1))for k in range(6)]
 tol=2*(b/2)**43+(48*b)**81/factorial(81)
 assert tol<F('1e-64') and ck[0]>F(1,15)
 moments=[x/ck[0]for x in ck]
 bare_cap=4*np.sqrt(2)*float(b)**1.5*float(ck[0])/(np.pi*float(h[0]))
 print('positive Haar cap p0,r0>=',float(cutoff),'single bare Wilson tilted mass',bare_cap,'uniform pre-normalized moment error',float(tol))
tm=[16**j*sum(F((-1)**k*comb(j,k))*moments[k]for k in range(j+1))for j in range(6)]
pc=fsolve([[tm[i+j]for j in range(3)]for i in range(3)],[-tm[i+3]for i in range(3)])
def poly(x):return ((x+pc[2])*x+pc[1])*x+pc[0]
grid=[F(i,128)for i in range(128*16+1)]
br=[(a,b)for a,b in zip(grid,grid[1:])if poly(a)*poly(b)<0]
assert len(br)==3
xnodes=[]
for a,b in br:
 sa=poly(a)>0
 for k in range(96):
  z=(a+b)/2
  if (poly(z)>0)==sa:a=z
  else:b=z
 xnodes.append((a+b)/2)
wn=[1-x/16 for x in xnodes]
wg=fsolve([[x**j for x in wn]for j in range(3)],moments[:3])
res=[abs(sum(w*x**k for x,w in zip(wn,wg))-moments[k])for k in range(6)]
assert all(0<x<1 for x in wn) and all(w>0 for w in wg) and sum(wg)==1
assert max(res)<F('1e-29')
print('3 radial nodes and positive mass',[(float(x),float(w))for x,w in zip(wn,wg)],'max EXACT moment residual',float(max(res)))
# Algebraic check of the S2 icosahedral (12-vertex) 5-design before rounding vertices.
# Label z=phi^2, z^2=3z-1. E[x^4] numerator=(1+z^2)/3; E[x^2y^2]=z/3, both have denominator (1+z)^2=5z.
def qm5(a,b):
 return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]+3*a[1]*b[1]
assert qm5((1,1),(1,1))==(0,5) and (qm5((0,1),(0,1))[0]+1,qm5((0,1),(0,1))[1])==(0,3)
phi=(1+np.sqrt(5.))/2
v0=[]
for u,v in product((-1.,1.),repeat=2):
 for i in range(3):
  v0.append(np.roll(np.array([0.,u,v*phi]),i)/np.sqrt(1+phi**2))
assert len(v0)==12
v0=np.array(v0)
assert np.max(np.abs(np.sum(v0*v0,axis=1)-1))<1e-15
assert np.max(np.abs(np.mean(v0**4,axis=0)-.2))<1e-15
# Derive finite conservative coefficient amplification for any radial degree 5 interpolation on [-1,1].
from itertools import combinations
xcheck=[F(-1)+F(2*i,5)for i in range(6)]
iv=[[fsolve([[x**i for x in xcheck]for i in range(6)],[F(i==j)for i in range(6)])[n]for n in range(6)]for j in range(6)]
amp=sum(abs(t)for row in iv for t in row)
assert amp<1000
print('radial coefficient amplification',amp, 'full finite moment replacement cap <1e-17 by bounded Dirac/cofactor')
pnodes=[(np.r_[float(x),d*np.sqrt(float(1-x*x))],w/12)for x,w in zip(wn,wg)for d in v0]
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


rrp=source(E4[0],E4[0]); rrn=source(E4[0],-E4[0]); RC=(rrp+rrn)/2-yp
RL=np.stack([(rrp-rrn)/2,*[source(E4[0],E4[i])-yp-RC for i in range(1,4)]])
assert np.max(np.abs(source(np.ones(4)/2,np.ones(4)/2)-yc-np.einsum('i,ijk->jk',np.ones(4)/2,yl)-RC-np.einsum('i,ijk->jk',np.ones(4)/2,RL)))<1e-13
Pspin=[]
for spin in (PP[6],PP[7]):
 ev,Q=np.linalg.eigh(spin); w=Q[:,ev>.5]
 assert w.shape==(4,2) and np.max(np.abs(mm(spin,w)-w))<1e-14
 Pspin.append(w)
# Exact factor E_r rank8: spatial spin projector on each end times plane perpendicular to true adjoint axis.
def rang(r):
 v=r[1:]; size=np.linalg.norm(v)
 if size>0:
  v=v/size; e=np.eye(3)[int(np.argmin(abs(v)))]; u=np.cross(v,e);u/=np.linalg.norm(u)
  W=np.c_[u,np.cross(v,u)]
 else: W=np.eye(3)[:,[0,2]]
 L=block_diag(*[np.kron(P,W) for P in Pspin])
 er=E(3,A.adjoint(r)-np.eye(3)); H=mm(L.conj().T,er)
 assert np.max(np.abs(mm(L,H)-er))<1e-14
 return L,H,er
Psub={}
for p,w in pnodes: # identical 84-node p and r rule; safely merge exact coincident p=I.
 k=tuple(p); Psub[k]=Psub.get(k,F(0))+w
PM=[(np.array(p),float(w),yc+np.einsum('i,ijk->jk',p,yl)) for p,w in Psub.items()]
RR=np.array(list(Psub)); rw=np.array([float(w) for w in Psub.values()]); nR=len(RR)
LR,HR,ER=map(np.array,zip(*[rang(r)for r in RR]))
YR=RC+np.einsum('ni,ijk->njk',RR,RL)
I8=np.eye(8); I36=np.eye(36)
def norms(A):return np.linalg.norm(A.reshape((len(A),-1)),axis=1)
zp,zq,zs=Z[:36],Z[36:60],Z[60:]
def positive_pf(K):
 Q,U=np.linalg.qr(K)
 n=K.shape[-1]
 Qs=np.swapaxes(Q.conj(),-1,-2)
 assert np.max(np.abs(mm(Q,U)-K))<3e-13 and np.max(np.abs(mm(Qs,Q)-np.eye(n)))<3e-13
 assert np.max(np.abs(Q))<2 and np.max(np.abs(U))<3
 out=np.exp(.5*np.sum(np.log(np.abs(np.diagonal(U,axis1=-2,axis2=-1))),axis=-1))
 return out
J0=I8+mm(mm(HR,zq[:,48:72]),LR)
x00=np.linalg.solve(J0,mm(HR,zq[:,:12])); x0=mm(LR,x00)
pf0=positive_pf(J0)

ZB=zs[:,72:144]; SPN=np.linalg.norm(S)
def major(a):
 return np.sqrt(np.linalg.norm(a,ord=1,axis=(-2,-1))*np.linalg.norm(a,ord=np.inf,axis=(-2,-1)))
assert major(ZB)<.36 and SPN<.001


# 3 active integrated p,q,r, 3 integrated remotes B, then true previously exterior w.
zp,zq,zb,zv=Z[:36],Z[36:60],Z[60:132],Z[132:]
assert len(zv)==24 and major(zv[:,144:168])<.36
assert np.linalg.norm(Z[:,12:],ord=1)<.36 and np.linalg.norm(Z[:,12:],ord=np.inf)<.36
print('actual seventh exterior support',geo[0][v7],geo[0][v8])
mx=np.zeros(10)
normk=3.572
eps1=5e-7; eps2=8e-7
Ts=np.empty((nR,24,24),complex)
def val(p,q,yp):
 d=A.adjoint(q)-np.eye(3)
 eq=block_diag(E(3,A.adjoint(p)-np.eye(3)),np.kron(np.eye(2),d),np.kron(np.eye(2),d.T))
 aa=I36+mm(eq,zp[:,12:48])
 bb=mm(eq,zp[:,48:72]); dd=mm(eq,zp[:,:12]); c0=mm(eq,zp[:,72:168])
 ax=np.linalg.solve(aa,np.c_[dd,bb,c0])
 x0,U,W=ax[:,:12],ax[:,12:36],ax[:,36:]
 assert np.max(np.abs(mm(aa,ax)-np.c_[dd,bb,c0]))<5e-13
 Zrr=zq[:,48:72]-mm(zq[:,12:48],U)
 J=I8+mm(mm(HR,Zrr),LR)
 hr=mm(HR,zq[:,:12]-mm(zq[:,12:48],x0))
 xr=mm(LR,np.linalg.solve(J,hr)); xa=x0-mm(U,xr)
 wrB=zq[:,72:144]-mm(zq[:,12:48],W[:,:72]); wrv=zq[:,144:168]-mm(zq[:,12:48],W[:,72:])
 # True r-block reduced right solves just to v (24 columns), and v's left solve.
 Vr=mm(LR,np.linalg.solve(J,mm(HR,wrv))); Va=W[:,72:]-mm(U,Vr)
 Dv=zv[:,48:72]-mm(zv[:,12:48],U)
 row=np.linalg.solve(J.transpose(0,2,1),mm(Dv,LR).transpose(0,2,1)).transpose(0,2,1)
 wrBv=mm(mm(row,HR),wrB)
 Zvb=zv[:,72:144]-mm(zv[:,12:48],W[:,:72])-wrBv
 Zbv=zb[:,144:168]-mm(zb[:,12:48],Va)-mm(zb[:,48:72],Vr)
 Zvv=zv[:,144:168]-mm(zv[:,12:48],Va)-mm(zv[:,48:72],Vr)
 zgB=zb[:,:12]-mm(zb[:,12:48],xa)-mm(zb[:,48:72],xr)
 zgv=zv[:,:12]-mm(zv[:,12:48],xa)-mm(zv[:,48:72],xr)
 y=yp+YR
 g0=np.trace(mm(mm(G[0],y[:,:,:12]-mm(y[:,:,12:48],xa)-mm(y[:,:,48:72],xr)),S),axis1=-2,axis2=-1).real
 Yv=y[:,:,144:168]-mm(y[:,:,12:48],Va)-mm(y[:,:,48:72],Vr)
 bv,cv=major(Zbv)+eps1,major(Zvb)+eps1
 source_L=np.linalg.norm(S)*(norms(Yv)+eps2) + 2.2e-6*normk*2*bv
 source_z=norms(zgv)+eps1+cv*normk*2*(norms(zgB)+eps1)
 tv=major(zv[:,144:168]-Zvv)+eps1+cv*normk*2*bv
 gr=np.abs(g0)+1.e-9+2.2e-6*normk*2*(norms(zgB)+eps1)
 assert max(norms(zgB))<.0057 and max(gr)<1e-5
 # Cap intended e<=.12. Pointwise comparison near v=I, true mass normalized by isolated v Pf.
 rho=4*tv/((1-.12*.36)*(1-.12*max(tv)/(1-.12*.36))**5)
 assert max(rho*.12)<.05
 Acoeff=1.04*(gr*rho+(1+.12*rho)*normk*source_L*source_z)
 Dcoeff=1.04*rho
 mx[:]=np.maximum(mx,[max(source_L),max(source_z),max(tv),max(gr),max(rho),max(norms(zgB)),max(bv),max(cv),max(norms(Yv)),max(Acoeff)])
 return np.array([np.sum(rw*Acoeff),np.sum(rw*Dcoeff)])
tot=np.zeros(2)
for k,i in enumerate(used):
 x,y=qcand[i]; t=np.sqrt(float(1-x*x-y*y)); qw=[]
 for tag in (0,1):
  w=sum(F(m)*row[9+k] for m,row in zip(mt[tag],A2));e=F('2e-26')*sum(abs(row[9+k])for row in A2)
  qw.append(float(abs(w)+e))
 for j in (range(8) if t else range(1)):
  a=np.pi*j/4;q=np.array([x,y,t*np.cos(a),t*np.sin(a)],float)
  for p,pw,py in PM:
   tot+=np.array(qw)*val(p,q,py)*pw/(8 if t else 1)
 print('outer transport q angular row',k,flush=True)
print('certified perturbation coefficients N,D per e for actual sixth-integrated fluid and seventh cap',tot,'max',mx)

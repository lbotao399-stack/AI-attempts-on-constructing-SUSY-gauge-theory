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
u0=2*V;u1=u0+1; r0=4*V+3*36;r1=r0+1; s0=3*36+3*6+3;s1=s0+1; t0=3*36+3*6;t1=t0+1; v00=3*36+3;v11=v00+1; v7=3*6+3;v8=v7+1;w7=3*36;w8=w7+1; j7=3*6;j8=j7+1
cols=np.r_[np.arange(12),np.arange(12*u0,12*u0+12),np.arange(12*u1,12*u1+12),np.arange(12*f0+6,12*f0+12),np.arange(6),np.arange(12*r0,12*r0+12),np.arange(12*r1,12*r1+12),np.arange(12*s0,12*s0+12),np.arange(12*s1,12*s1+12),np.arange(12*t0,12*t0+12),np.arange(12*t1,12*t1+12),np.arange(12*v00,12*v00+12),np.arange(12*v11,12*v11+12),np.arange(12*v7,12*v7+12),np.arange(12*v8,12*v8+12),np.arange(12*w7,12*w7+12),np.arange(12*w8,12*w8+12),np.arange(12*j7,12*j7+12),np.arange(12*j8,12*j8+12),np.arange(12*f0,12*f0+12),np.arange(12*f1,12*f1+12)]
rhs=np.eye(72)[:,np.r_[np.arange(12),(cols[12:]//(V*12))*12+cols[12:]%12]]
roots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
out=np.zeros((6,6,6,72,240),complex)
def mm(a,b):return np.einsum("...ij,...jk->...ik",a,b,optimize=False)
for k in product(range(6),repeat=3):
 mat=np.eye(72,dtype=complex)*4; ph=roots[list(k)]
 for t in range(6):
  I=slice(12*t,12*t+12)
  for a in (1,2,3):
   mat[I,I]-=ph[a-1]*np.kron(PP[2*a],R[t,a])+ph[a-1].conjugate()*np.kron(PP[2*a+1],R[t,a].T)
  q=(t+1)%6;J=slice(12*q,12*q+12);sg=-1 if t==5 else 1
  mat[I,J]-=sg*np.kron(PP[0],R[t,0]);mat[J,I]-=sg*np.kron(PP[1],R[t,0].T)
 out[k]=np.linalg.solve(mat,rhs)*np.r_[np.ones(24),np.repeat(roots[k[2]].conjugate(),12),np.ones(12),np.repeat(roots[k[0]*3%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[(sum(k)*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[((k[0]+k[1])*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[((k[0]+k[2])*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[((k[1]+k[2])*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[(k[0]*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.repeat(roots[(k[1]*3)%6].conjugate(),24)*np.r_[np.ones(12),np.repeat(roots[k[2]].conjugate(),12)],np.ones(12),np.repeat(roots[k[0]].conjugate(),12)]
base=np.fft.ifftn(out,axes=(0,1,2)).reshape(V,6,12,240).transpose(1,0,2,3).reshape(15552,240)
def E(axis,d):
 e=np.zeros((24,24),complex)
 e[:12,12:]=-np.kron(PP[2*axis],d)
 e[12:,:12]=-np.kron(PP[2*axis+1],d.T)
 return e
def upd(A,B,E):
 return np.linalg.solve(np.eye(len(E))+mm(E,A),mm(E,B))
t5=E(1,A.adjoint(A.quat(1,-eps))-A.adjoint(A.quat(1,eps)))
H=base[:,:216]-mm(base[:,216:],upd(base[cols[216:],216:],base[cols[216:],:216],t5))
Z=H[np.r_[cols[12:36],np.arange(6,12),np.arange(12*f0,12*f0+6),cols[48:216]]]
Hh=H.reshape(1296,4,3,216)
ns={}
exec(Path("e07_s3_directed.py").read_text().split("def residual")[0].replace("geo[0][:,0]==2",f"np.isin(geo[0][:,0],{best})").replace("nxt,prv=geo[1:];",f"field[{f0},1]=2; nxt,prv=geo[1:];"),ns)
ro,F0=ns["exact_tables"](0,geo)
for k in range(18):
 rr=np.zeros((15552,12),complex);rr[cols[12*k:12*k+12]]=np.eye(12)
 residual(Hh[...,12*k:12*k+12],ro,geo,PP,0.,rr.reshape(1296,4,3,12))
zmax=np.linalg.norm(Z[:,12:],ord=2);print("support spectral norm",zmax)
print("support row col",np.linalg.norm(Z[:,12:],ord=1),np.linalg.norm(Z[:,12:],ord=np.inf))
certspec=np.sqrt(np.linalg.norm(mm(Z[:,12:].conj().T,Z[:,12:]),ord=np.inf))+2e-9
print('directed Gram row bound',certspec)
assert certspec<.29
uu=U[ts].copy(); uu[f0,1]=A.quat(1,-eps)
sp=staple(uu,geo[1],geo[2],np.array([u0]),3)[0]
assert np.max(np.abs(sp-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([r0]),3)[0]-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([s0]),3)[0]-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([t0]),3)[0]-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([v00]),3)[0]-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([v7]),3)[0]-[6,0,0,0]))<1e-15
assert np.max(np.abs(staple(uu,geo[1],geo[2],np.array([w7,j7]),3)[0]-[6,0,0,0]))<1e-15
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
  dp=(Hh[b]-Hh[a]).reshape(-1,216)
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
if False: # no cap: preserve original unrestricted p/r native rule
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



Zv=Z[132:156,144:168]; soloV=mm(LR,np.linalg.solve(I8+mm(mm(HR,Zv),LR),HR))
fV=positive_pf(I8+mm(mm(HR,Zv),LR))
isolated_s_pf=np.sum(rw*fV)
Mv=np.einsum('i,ijk->jk',rw*fV,soloV,optimize=False)/isolated_s_pf
tmx=[16**j*sum(F((-1)**k*comb(j,k))*four_ref[k]for k in range(j+1))for j in range(8)]
pcx=fsolve([[tmx[i+j]for j in range(4)]for i in range(4)],[-tmx[i+4]for i in range(4)])
def polx(x):return sum(c*x**j for j,c in enumerate(pcx))+x**4
grid=[F(i,128)for i in range(128*16+1)]
bx=[(a,b)for a,b in zip(grid,grid[1:])if polx(a)*polx(b)<0]
assert len(bx)==4
wx=[]
for a,b in bx:
 sa=polx(a)>0
 for k in range(96):
  z=(a+b)/2
  if (polx(z)>0)==sa:a=z
  else:b=z
 wx.append(1-(a+b)/32)
wt=fsolve([[x**j for x in wx]for j in range(4)],four_ref[:4])
assert min(wt)>0 and max(abs(sum(w*x**k for x,w in zip(wx,wt))-four_ref[k])for k in range(8))<F('1e-28')
m2s=0.
for x,w in zip(wx,wt):
 for ax in v0:
  r=np.r_[float(x),ax*np.sqrt(float(1-x*x))]
  la,ha,_=rang(r)
  ps=positive_pf(I8+mm(mm(ha,Zv),la))
  m2s+=4*float(1-x*x)*float(w)*ps/12
m2s=(m2s+2e-6)/(isolated_s_pf-3e-7); ebar=np.sqrt(m2s)
assert .20<m2s<.26
print('original isolated positive s mass moment E ||Ed||^2 upper',m2s,'and sqrt',ebar)


caseid=int(sys.argv[2])
Bpath="e07_sixth_true_moment.npz" if caseid==2 else "e07_sixth_alt_true_moment.npz"
Brec=np.load(Bpath); assert np.max(np.abs(Brec['Z']-Z[60:132,72:144]))<1e-13
M_B=Brec['M']; Z_B=float(Brec['mass'])
A=Z[60:132,144:168]; B=Z[132:156,72:144]
tmax=max(major(A),major(B))+2e-9
eta=1.50*tmax; rho=(1-eta*eta)**(-4)-1
assert eta<.03
merr=((1+rho)*eta**2*1.50/(1-eta)+2*rho*(1+eta)*1.50)/(1-rho)+5e-6
M=block_diag(M_B,Mv)-np.block([[np.zeros((72,72)),mm(mm(M_B,A),Mv)],[mm(mm(Mv,B),M_B),np.zeros((24,24))]])
z_scale_center=Z_B*isolated_s_pf*(1-.5*np.trace(mm(mm(mm(Mv,B),M_B),A)).real)
scale_rem=(2/(1-eta**2)+8*np.exp(4*eta**2/(1-eta**2))/(1-eta**2)**2)*eta**4+2e-6
rhoall=(1-(2/(1-2*.29)*tmax)**2)**(-4)-1
bm2=(1+rhoall)/(1-rhoall)*(.7411+m2s)
assert bm2<1.05 and .97<z_scale_center<.98
print('actual same-law fourth-remote W/Pf singleton mass, plus full-four composition',isolated_s_pf,m2s,tmax,eta,merr,z_scale_center,scale_rem,bm2)

# Actual source-independent new pair W,J conditioned on the same original Green, never inferred from previous remotes.
import e07_homogeneous_control as A

Zpair=Z[156:,168:216]
# Restore original gauge helper shadowed by local cross variable.
import e07_homogeneous_control as A
zp,zq,zb=Z[:36],Z[36:60],Z[60:]
mx=np.zeros(7); rawmax=np.zeros(4)
C=np.kron(np.eye(12),np.kron(mm(G[0],G[2]),np.eye(3)))
KP=block_diag(*[np.kron(P,np.eye(3))for P in Pspin]*6)
Q=mm(C,KP); assert np.max(np.abs(mm(Q.conj().T,Q)-np.eye(72)))<1e-14
Rminus=mm(-C,Q)
zr=mm(Z[:,72:216],Rminus)
zl=mm(Q.T,zb)
def val(p,q,yp,verify=False):
 d=A.adjoint(q)-np.eye(3)
 eq=block_diag(E(3,A.adjoint(p)-np.eye(3)),np.kron(np.eye(2),d),np.kron(np.eye(2),d.T))
 aa=I36+mm(eq,zp[:,12:48]); bb=mm(eq,zp[:,48:72]); dd=mm(eq,zp[:,:12])
 bs=mm(eq,zr[:36])
 ax=np.linalg.solve(aa,np.c_[dd,bb,bs])
 xA,U,V=ax[:,:12],ax[:,12:36],ax[:,36:]
 assert np.max(np.abs(mm(aa,ax)-np.c_[dd,bb,bs]))<3e-13
 dz=zq[:,48:72]-mm(zq[:,12:48],U); rz=zq[:,:12]-mm(zq[:,12:48],xA)
 J=I8+mm(mm(HR,dz),LR)
 h=mm(HR,rz); tx=np.linalg.solve(J,h); XR=mm(LR,tx)
 XA=xA-mm(U,XR)
 assert np.max(np.abs(mm(J,tx)-h))<3e-13
 assert np.max(np.abs(mm(aa,XA)+mm(bb,XR)-dd))<6e-13
 # Actual native residual in full r coordinates, not just on image-eight factors.
 assert np.max(np.abs(XR+mm(ER,mm(zq[:,12:48],XA)+mm(zq[:,48:72],XR)-zq[:,:12])))<6e-13
 fa=positive_pf(aa); fr=positive_pf(J); rf=fa*fr; r0=fa*pf0
 y=yp+YR
 base=y[:,:,:12]-mm(y[:,:,12:48],xA)
 eff=base+mm(mm(y[:,:,12:48],U)-y[:,:,48:72],XR)
 sep=base-mm(y[:,:,48:72],x0)
 vs_rhs=mm(HR,zr[36:60]-mm(zq[:,12:48],V))
 vs=np.linalg.solve(J,vs_rhs)
 VR=mm(LR,vs); VA=V-mm(U,VR)
 assert np.max(np.abs(mm(aa,VA)+mm(bb,VR)-bs))<6e-13
 assert np.max(np.abs(VR+mm(ER,mm(zq[:,12:48],VA)+mm(zq[:,48:72],VR)-zr[36:60])))<6e-13
 cross=mm(zl[:,12:48],V)+mm(mm(zl[:,48:72]-mm(zl[:,12:48],U),LR),vs)
 stats=[np.max(norms(y[:,:,:72])),np.max(norms(XA)),np.max(norms(XR)),np.max(rf)]
 rawmax[:]=np.maximum(rawmax,stats)
 assert stats[0]<.25 and stats[1]<1.05 and stats[2]<.04 and stats[3]<1.6
 eg=zl[:,:12]-mm(zl[:,12:48],XA)-mm(zl[:,48:72],XR)
 ey=mm(y[:,:,72:216],Rminus)-mm(y[:,:,12:48],VA)-mm(y[:,:,48:72],VR)

 g=np.trace(mm(mm(G[0],eff),S),axis1=-2,axis2=-1).real
 return rf,g,cross,eg,ey







def nF(x):
 return np.linalg.norm(x.reshape(len(x),-1),axis=1)
row,col=np.triu_indices(72,1)
import time
start=time.monotonic()
bsum=np.zeros(5); extra=np.zeros(5); nn=0; mmax=np.zeros(7); coverage=0.
K1=np.zeros((72,72),complex); ferr=0.; fref=0.; higher=np.zeros(2)
v=2.02
for ix,i0 in enumerate(used):
 x,y=qcand[i0]; rad=np.sqrt(float(1-x*x-y*y))
 mw=float(sum(F(z)*row0[9+ix]for z,row0 in zip(mt[0],A2))); me=float(F(2,10**26)*sum(abs(row0[9+ix])for row0 in A2))
 for j in (range(8) if rad else (0,)):
  q=np.array([x,y,rad*np.cos(np.pi*j/4),rad*np.sin(np.pi*j/4)],float)
  for p,pw,yp in PM:
   rf,g,T,eg,Y=val(p,q,yp)
   assert np.max(np.abs(T+np.swapaxes(T,-1,-2)))<3e-12
   e=mm(eg,S); Y=mm(G[0],Y); b=mm(e,Y); B=b-np.swapaxes(b,-1,-2)
   normsT=np.array([nF(T[:,:48,:48])/np.sqrt(2),nF(T[:,48:,48:])/np.sqrt(2),nF(T[:,:48,48:])])
   normsB=np.array([nF(B[:,:48,:48])/np.sqrt(2),nF(B[:,48:,48:])/np.sqrt(2),nF(B[:,:48,48:])])
   # Map independent native T input error to restriction Frobenius. C and D as before, rectangular min dimension=24.
   dt=np.array([5e-9,4e-9,5e-9])[:,None]
   δb=2*((nF(e)+3.1e-11)*3.01e-7+(nF(Y)+3.01e-7)*3.1e-11)+1e-16
   # Formula for exact 2+2 uses outer product and cross exterior square; leave sqrt bound conservative.
   def terms(X,Y,G):
    u,v,z=X; r,s,t=Y
    return np.array([G*(u*v+z*z)+r*v+u*s+2*z*t,
      G*u*z+r*z+u*t, G*v*z+s*z+v*t,G*u*u+2*u*r,G*v*v+2*v*s])
   plain=pw*rw/(8 if rad else 1)
   w=abs(mw)*plain*rf
   wbound=w+plain*(abs(mw)*4e-7+me*1.6)
   a=terms(normsT,normsB,abs(g))
   tF=nF(T)+9e-9; bup=np.sqrt(8.)*nF(B)+δb
   # Exact prior normalized original C×WJ law, exercised on both positive compact rules.
   # v=2.02 ≥1.92/(1-1.92*.0243) bounds U on the entire actual compact joint support.
   xx=v*tF; assert max(xx)<.009
   q2=78*xx**2; q1=13*xx
   h3=q2*(14*xx/3)/(1-14*xx/3)
   h2=q1*(7*xx)/(1-7*xx)
   higher+=np.array([np.sum(wbound*(abs(g)+5e-10)*h3),np.sum(wbound*.5*v*bup*h2)])
   nw=plain*mw*rf
   K1+=np.einsum('i,ijk->jk',-.5*nw,B+T*g[:,None,None],optimize=False)
   # Tight common first-M input uncertainty in nuclear norm, with actual small native g.
   bd=np.sqrt(8.)*nF(B)
   td=24*tF
   total=.5*(bd+abs(g)*td)
   ed=.5*(δb+(abs(g)+5e-10)*1.0e-9*72+5e-10*td)
   ferr+=float(np.sum(wbound*ed + (wbound-w)*(total+ed)))
   fref+=float(np.sum(w*total))

   s=terms(normsT+dt,normsB+δb,abs(g)+5e-10)
   bsum+=np.sum(a*w,axis=1); extra+=np.sum(s*wbound-a*w,axis=1)
   coverage+=sum(w);nn+=len(rf)
   mmax=np.maximum(mmax,[*np.max(normsT,axis=1),*np.max(normsB,axis=1),np.max(abs(g))])
 print('actual mixed-geometry bounded row',ix,'active',nn,'abs envelope',bsum,'input',extra,'time',time.monotonic()-start,flush=True)
 np.savez('e07_t2_projected_pair.npz',row=ix,n=nn,abs=bsum,err=extra,mmax=mmax,coverage=coverage,K1=K1,ferr=ferr,fref=fref,higher=higher,correction=np.einsum('ij,ji->', mm(mm(Q.conj().T,mm(C,np.load('e07_nine_shared_2.npz')['M'])),Q.conj()),K1,optimize=False))
assert nn==84240
print('complete t1 original five blocks and higher tail',bsum,extra,'higher',higher,'first-M norm',np.linalg.norm(K1),'first input uncertainty',ferr, 'maxes',mmax,'time',time.monotonic()-start,flush=True)

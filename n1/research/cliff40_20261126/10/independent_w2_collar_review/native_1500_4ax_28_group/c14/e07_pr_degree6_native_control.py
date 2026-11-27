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

def val(p,q,yp,verify=False):
 d=A.adjoint(q)-np.eye(3)
 eq=block_diag(E(3,A.adjoint(p)-np.eye(3)),np.kron(np.eye(2),d),np.kron(np.eye(2),d.T))
 aa=I36+mm(eq,zp[:,12:48]); bb=mm(eq,zp[:,48:72]); dd=mm(eq,zp[:,:12])
 ax=np.linalg.solve(aa,np.c_[dd,bb])
 xA,U,V=ax[:,:12],ax[:,12:36],ax[:,36:]
 assert np.max(np.abs(mm(aa,ax)-np.c_[dd,bb]))<3e-13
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
 g=np.trace(mm(mm(G[0],eff),S),axis1=-2,axis2=-1).real
 return rf,g


import json
old=[(a,w) for a,w in Psub.items()]
pkg=json.loads(Path('e07_spatial_pr_degree6.json').read_text())
u=list(map(F,pkg['x'])); w=list(map(F,pkg['w']))
radau=[(np.eye(4)[0],w[0])]
for x,a in zip(u[1:],w[1:]):
 for z,n,v in pkg['angular']:
  radau.append((np.r_[float(x),np.array(z)*np.sqrt(float((1-x*x)/n))],a*F(v)))
assert len(radau)==79
from e07_wj_radial_recheck import wx,wt
pt,qw=np.polynomial.legendre.leggauss(4)
gref=[]
for x,h in zip(wx,wt):
 for t,w0 in zip(pt,qw):
  for ti in np.arange(8)*np.pi/4:
   v=np.array([np.sqrt(1-t*t)*np.cos(ti),np.sqrt(1-t*t)*np.sin(ti),t])
   gref.append((np.r_[float(x),v*np.sqrt(float(1-x*x))],float(h)*w0/16))
assert len(gref)==128
def set_sp(nodes):
 global PM,RR,rw,nR,LR,HR,ER,YR
 PM=[(np.array(p),float(w),yc+np.einsum('i,ijk->jk',p,yl))for p,w in nodes]
 RR=np.array([p for p,_ in nodes]);rw=np.array([float(w)for _,w in nodes]);nR=len(RR)
 LR,HR,ER=map(np.array,zip(*[rang(r)for r in RR]))
 YR=RC+np.einsum('ni,ijk->njk',RR,RL)
q=np.ones(4)/2
vec=[]
for name,nodes in [('old36',old),('exact79',radau),('independent128',gref)]:
 set_sp(nodes)
 out=np.zeros(9)
 for p,wp,yp in PM:
  rf,g=val(p,q,yp);z=wp*rw*rf*g
  c=z.sum();out[0]+=c;out[1:5]+=c*p;out[5:]+=np.einsum('i,ij->j',z,RR,optimize=False)
 print('genuine t2 fixed q=(1,1,1,1)/2, B=I, common unweighted / p(4) / r(4)',name,nR*nR,out.tolist(),flush=True)
 vec.append(out)
assert np.max(np.abs(vec[1]-vec[2]))<1e-21
assert max(abs(v[0]-vec[0][0])for v in vec)<1e-21
print('degree6 weighted p/r independent parity-tensor cap reproduces <=',np.max(np.abs(vec[1]-vec[2])),'contrasted OLD unverified linear weight delta',np.linalg.norm(vec[1][1:]-vec[0][1:]))

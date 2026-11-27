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
best=tuple(map(int,sys.argv[4])) if len(sys.argv)>4 else (2,)
loc=int(sys.argv[3]) if len(sys.argv)>3 else 0
assert loc in (0,5)
for t in best:U[t,1]=A.quat(1,-eps)
rota=A.adjoint(U)
rows=[*range(66,72),*range(6)]
cols=[*range(6,12),*range(12*5*V,12*5*V+6)]
rhs=np.eye(72)[:,[*range(12),*rows,*range(60,72),*range(60,72)]]
roots=np.array([1,.5+1j*np.sqrt(3)/2,-.5+1j*np.sqrt(3)/2,-1,-.5-1j*np.sqrt(3)/2,.5-1j*np.sqrt(3)/2])
out=np.zeros((6,6,6,72,48),complex)
for k in product(range(6),repeat=3):
 D=np.eye(72,dtype=complex)*4;ph=roots[list(k)]
 for t in range(6):
  I=slice(12*t,12*t+12)
  for i in (1,2,3):
   D[I,I]-=ph[i-1]*np.kron(PP[2*i],rota[t,i])+ph[i-1].conjugate()*np.kron(PP[2*i+1],rota[t,i].T)
  q=(t+1)%6;J=slice(12*q,12*q+12);sg=-1 if t==5 else 1
  D[I,J]-=sg*np.kron(PP[0],rota[t,0]);D[J,I]-=sg*np.kron(PP[1],rota[t,0].T)
 out[k]=np.linalg.solve(D,rhs)*np.r_[np.ones(24),np.repeat(roots[(k[0]*loc)%6].conjugate(),12),np.repeat(roots[(k[0]*(loc+1))%6].conjugate(),12)]
GG=np.fft.ifftn(out,axes=(0,1,2)).reshape(V,6,12,48).transpose(1,0,2,3).reshape(15552,48)
x0=5*V+36*loc; x1=5*V+36*((loc+1)%6)
iref=[*range(12*x0,12*x0+12),*range(12*x1,12*x1+12)]
delta=A.adjoint(A.quat(1,-eps))-A.adjoint(A.quat(1,eps))
Edef=np.zeros((24,24),complex)
Edef[:12,12:]=-np.kron(PP[2],delta)
Edef[12:,:12]=-np.kron(PP[3],delta.T)
def mm(a,b):return np.einsum("...ij,...jk->...ik",a,b,optimize=False)
D0=np.eye(24)+mm(Edef,GG[iref,24:])
Gtmp=GG[:,:24]-mm(GG[:,24:],np.linalg.solve(D0,mm(Edef,GG[iref,:24])))
Kcols=Gtmp[cols]; Gfull=Gtmp.reshape(1296,4,3,24)
def E(q):
 d=A.adjoint(q)-np.eye(3)
 return block_diag(np.kron(np.eye(2),d),np.kron(np.eye(2),d.T))
# Native exact tables differ only in rational eps for this specified fixture.
from pathlib import Path
from e07_s3_directed import residual,fix,mul,Nfix
ns={}
exec(Path("e07_s3_directed.py").read_text().split("def residual")[0].replace("e=C(1)/200",f"e=C({eps.numerator})/{eps.denominator}").replace("geo[0][:,0]==2",f"np.isin(geo[0][:,0],{best})").replace("nxt,prv=geo[1:];", f"field[{x0},1]=2; nxt,prv=geo[1:];"),ns)
ro,F0=ns["exact_tables"](0,geo)
for g,ii in enumerate((list(range(12)),[i//12*V*12+i%12 for i in rows])):
 rr=np.zeros((15552,12),complex);rr[ii]=np.eye(12)
 residual(Gfull[:,:,:,12*g:12*(g+1)],ro,geo,PP,0.,rr.reshape(1296,4,3,12))
nh={}
exec(Path("e07_s3_directed.py").read_text().split("def residual")[0].replace("e=C(1)/200",f"e=C({eps.numerator})/{eps.denominator}").replace("geo[0][:,0]==2",f"np.isin(geo[0][:,0],{best})"),nh)
rhom,_=nh["exact_tables"](0,geo)
for g,x in enumerate((x0,x1)):
 rr=np.zeros((15552,12),complex);rr[12*x:12*x+12]=np.eye(12)
 residual(GG[:,24+12*g:36+12*g].reshape(1296,4,3,12),rhom,geo,PP,0.,rr.reshape(1296,4,3,12))
QQ,RR=qr(D0)
assert np.max(np.abs(mm(QQ,RR)-D0))<1e-13 and np.max(np.abs(mm(QQ.T.conj(),QQ)-np.eye(24)))<1e-13
ss=np.linalg.svd(D0,compute_uv=False)
assert ss[-1]>.9
from decimal import Decimal,localcontext
assert np.max(np.abs(QQ))<2 and np.max(np.abs(RR))<3
assert np.max(np.abs(np.tril(RR,-1)))==0
with localcontext() as ctx:
 ctx.prec=70
 L=Decimal(0)
 for z in np.diag(RR):
  h=F(float(z.real))**2+F(float(z.imag))**2
  assert F('.8')<h<2
  L+=(Decimal(h.numerator)/Decimal(h.denominator)).ln()/4
print("native physical q=I rank24 point Pf log",str(L))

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

for nm,q in (
 ("I",np.array([1.,0.,0.,0.])),
 ("axis1",np.array([0.,1.,0.,0.])),
 ("axis2",np.array([0.,0.,1.,0.])),
 ("mix12",np.array([.5,.5,.5,.5])),
 ("dipole",np.array([.6,.8,0.,0.])),
 ("dipole_rev",np.array([.6,-.8,0.,0.])),
):
 raw,pf=value(q)
 print("native individual seam",nm,"raw",float(raw),"pf",float(pf))
 if nm=="axis2":
  ee=E(q);k=np.eye(12)+mm(ee,Kcols)[:,12:]
  qq,rr=qr(k);sums=np.max(np.sum(np.abs(qq)[:,:,None]*np.abs(rr)[None,:,:],axis=1))
  assert sums<5 and np.max(np.abs(mm(qq,rr)-k))<1e-13
  assert np.max(np.abs(mm(qq.T.conj(),qq)-np.eye(12)))<1e-13 and np.max(np.abs(np.tril(rr,-1)))==0
  with localcontext() as ctx:
   ctx.prec=70
   logs=0
   for z in np.diag(rr):
    h=F(float(z.real))**2+F(float(z.imag))**2
    logs+=(Decimal(h.numerator)/Decimal(h.denominator)).ln()/4
   print("axis2 dyadic QR pf",str(logs.exp()),"dot_abs_mass",sums)

# Reflected conic average, eight angles at every disk point. True staple axis color 1.
points=[(0.,0.),(.5,0.),(.75,0.),(0.,.5),(0.,.75),(.5,.5),(.5,-.5),(.75,.5),(.5,.75)]
atoms=[(0,0),(2,0),(1,1),(0,2),(4,0),(3,1),(2,2),(1,3),(0,4)]
def avg(x,y):
 r=np.sqrt(1-x*x-y*y)
 u=[]
 for k in range(8):
  phase=k*np.pi/4
  u.append(value(np.array([x,y,r*np.cos(phase),r*np.sin(phase)])))
 return np.sum(u,axis=0)/8
raw=[avg(x,y)for x,y in points]
A1=[[F(x)**i*F(y)**j for i,j in atoms]+[F(k==l)for l in range(9)]for k,(x,y) in enumerate(points)]
for i in range(9):
 j=next(j for j in range(i,9)if A1[j][i]);A1[i],A1[j]=A1[j],A1[i];z=A1[i][i];A1[i]=[x/z for x in A1[i]]
 for j in range(9):
  if j!=i:z=A1[j][i];A1[j]=[x-z*y for x,y in zip(A1[j],A1[i])]
Coeff=[]
for (i,j),row in zip(atoms,A1):
 wt=row[9:]; norm=sum(abs(e)for e in wt)
 pref=[sum(e*F(float(y[k]))for e,y in zip(wt,raw))for k in (0,1)]
 eps0=F(2,10**10)*norm;eps1=F(1,10**7)*norm
 Coeff.append(((pref[0]-eps0,pref[0]+eps0),(pref[1]-eps1,pref[1]+eps1)))
 print('coeff',(i,j),'Q',list(map(float,Coeff[-1][0])),'Pf',list(map(float,Coeff[-1][1])))
from e07_retained_bin_budget import bins,series
import json
with open(f"e07_seam_two_slice_coeff_{loc}_{best}.json","w")as f:json.dump(dict(basis=atoms,coeffs=[[[str(v)for v in t] for t in p]for p in Coeff]),f)
from math import factorial,comb
from decimal import Decimal as D,localcontext
from functools import lru_cache
cc=(1-eps*eps)/(1+eps*eps);ss=2*eps/(1+eps*eps)
# Rational, literal native AP exterior Wilson link words for six temporal plaquettes reading q.
II=(F(1),F(0),F(0),F(0))
qa=(cc,ss,F(0),F(0)); qm=ns['qinv'](qa); qb=(cc,F(0),ss,F(0))
qm0=(5,0,0,0)
def wfields(z,d,q):
 if d==0:return q if z==qm0 else II
 if d==1:return qm if z[0] in best or z==(5,loc,0,0) else qa
 if d==2:return qb
 return II
def sh(z,d,k):
 a=list(z);a[d]=(a[d]+k)%6;return tuple(a)
def wp(z,axis,q):
 out=II
 for d,k in ((0,1),(axis,1),(0,-1),(axis,-1)):
  if k<0:z=sh(z,d,k); f=ns['qinv'](wfields(z,d,q))
  else:f=wfields(z,d,q);z=sh(z,d,k)
  out=ns['qmul'](out,f)
 return out
def ww(q):
 f=[p[0] for i in range(1,4) for p in (wp(qm0,i,q),wp(sh(qm0,i,-1),i,q))]
 assert f[4]==q[0]
 return 8*(sum(f)-f[4])
av=[ww(tuple(F(j==i)for j in range(4))) for i in range(4)]
assert av==[8*(4+cc*cc-ss*ss),(-1 if loc==0 else 1)*16*cc*ss,0,0]
ac,ad=av[:2]; assert 0<ac<40 and 0<abs(ad)<F('.321') and ac*ac+ad*ad<1600
print('exact nonaxial staple actual a0,a1',list(map(float,av)))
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
 for ab,u,v in zip(atoms,mt[0],mt[1]):print("weighted moments",ab,str(u),str(v))
 err=F(2,10**26)
 for kk,coeffid in ((0,0),(1,1)):
  prodlo=F(0); prodhi=F(0)
  for a,m in enumerate(mt[kk]):
   v=F(m); t=[x*h for x in Coeff[a][coeffid]for h in (v-err,v+err)]
   prodlo+=min(t);prodhi+=max(t)
  print('independent coefficient box contraction',coeffid,float(prodlo),float(prodhi))
 # Preserve coefficient shared-node dependency with moment weights times exact inverse.
 def joined(tag,ic,rad):
  lo=F(0);hi=F(0)
  for k,y in enumerate(raw):
   v=sum(F(m)*row[9+k] for m,row in zip(mt[tag],A1)); e=err*sum(abs(row[9+k])for row in A1)
   m=F(float(y[ic])); a=[x*y for x in (v-e,v+e)for y in(m-rad,m+rad) ]
   lo+=min(a);hi+=max(a)
  return lo,hi
 rn=joined(0,0,F(2,10**10)); rd=joined(1,1,F(1,10**7));assert rd[0]>0
 rat=[v/w for v in rn for w in rd]
 print('original matched nonaxial full conditional',float(min(rat)),float(max(rat)))
# LP proposes a deterministic degree-4 rule minimizing total variation;
# all used weights are then certified by exact rational moment Vandermonde.
from scipy.optimize import linprog
cand=[(F(i,8),F(j,8))for i in range(9)for j in range(-8,9)if i*i+j*j<=64]
P=np.array([[float(x**i*y**j)for x,y in cand]for i,j in atoms])
fac=F(1,10**5); vec=np.array([float(F(m)/fac)for m in mt[0]])
lp=linprog(np.ones(2*len(cand)),A_eq=np.c_[P,-P],b_eq=vec,bounds=(0,None),method="highs")
assert lp.success
used=np.flatnonzero(abs(lp.x[:len(cand)]-lp.x[len(cand):])>1e-8)
print('proposed nodes',[(str(cand[i][0]),str(cand[i][1]))for i in used])
assert len(used)==9
A2=[[cand[k][0]**i*cand[k][1]**j for i,j in atoms]+[F(a==b)for b in range(9)] for a,k in enumerate(used)]
for i in range(9):
 j=next(j for j in range(i,9)if A2[j][i]);A2[i],A2[j]=A2[j],A2[i];z=A2[i][i];A2[i]=[x/z for x in A2[i]]
 for j in range(9):
  if j!=i:z=A2[j][i];A2[j]=[x-z*y for x,y in zip(A2[j],A2[i])]
cells=[avg(*map(float,cand[k])) for k in used]
def jj(tag,ic,rad):
 lo=F(0);hi=F(0);norm=F(0)
 for k,y in enumerate(cells):
  v=sum(F(m)*row[9+k] for m,row in zip(mt[tag],A2));e=err*sum(abs(row[9+k])for row in A2)
  norm+=abs(v)+e
  c=F(float(y[ic])); s=[x*y for x in (v-e,v+e)for y in (c-rad,c+rad)]
  lo+=min(s);hi+=max(s)
 return lo,hi,norm
r2=jj(0,0,F(2,10**10));z2=jj(1,1,F(1,10**7));assert z2[0]>0
t2=[x/z for x in r2[:2]for z in z2[:2]]
print('native optimized exact-weight rule TV',float(r2[2]),float(z2[2]),'conditional all n',float(min(t2)),float(max(t2)))

print("matched numerator, original denominator",*[tuple(map(float,q[:2]))for q in (r2,z2)])

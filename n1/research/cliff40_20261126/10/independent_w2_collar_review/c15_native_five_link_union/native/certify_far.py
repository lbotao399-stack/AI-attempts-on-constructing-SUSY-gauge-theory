from pathlib import Path
from fractions import Fraction as F
import numpy as np
src=Path('check_native_six_rhs.py').read_text().split('def model(k):')[0]
exec(compile(src,'<original-literal-stencil-roster>','exec'))
D0=np.load('physical_compressed.npz')
AA=2**34; BB=2**25
def roundq(x):return round(F(x)*BB)
def rdiv(x,b):return (x+b//2)//b
eye=np.eye(3,dtype='int64')
def exactrot(c,u):
 a=(1-u*u)/(1+u*u);b=2*u/(1+u*u);v=[0,0,0];v[c]=1;x,y,z=v
 K=np.array([[0,-z,y],[z,0,-x],[-y,x,0]],dtype='int64')
 return np.array([[F(int(i))+2*a*b*int(j)+2*b*b*int(k) for i,j,k in zip(ri,rj,rk)] for ri,rj,rk in zip(eye,K,K@K)],dtype=object)
Rg=exactrot(1,F(1,1300));dflt=np.broadcast_to(eye*BB,(4,N,3,3)).copy()
dflt[0,xs[:,0]==1]=np.diag([1,-1,-1])*BB
for x,a,c,u in [((0,1,0,0),2,1,F(1,1300)),((1,0,0,0),0,2,F(1,7)),((0,1,1,0),1,0,F(1,4))]:
 dflt[a,ix(x)]=np.vectorize(roundq,otypes=['int64'])(exactrot(c,u))
Ui=dflt*ap[:,:,None,None].astype('int64')
Qh=np.empty((16,81,3,3),dtype='int64')
# Only actual changed intra-cell link e' occurs in Q. Tree identity and Gaussian AP sign
# are retained; other nontrivial fine links are physically intercell.
e1=(0,1,0,0);e2=(0,1,1,0)
for k,c in enumerate(cp):
 for j,o in enumerate(offs):
  P=paths[j]; f=b=0
  if k==0:
   for path in P:
    x=np.asarray(c).copy()
    for a,s in path:
     y=x.copy();y[a]+=s
     f+=tuple(x)==e1 and tuple(y)==e2
     b+=tuple(x)==e2 and tuple(y)==e1
     x=y
  u=(eye*(len(P)-f-b)+Rg*f+Rg.T*b)
  sg=-1 if c[0]==0 and o[0]==-1 else 1
  Qh[k,j]=np.vectorize(roundq,otypes=['int64'])(u*F(sg,9*len(P)))
print('exact changed native Q entries',np.count_nonzero(Qh[0]-np.asarray([eye*round(F(BB,9))*(-1 if o[0]==-1 else 1) for o in offs])))
assert np.max(np.abs(Qh))<=BB//8
assert 243*(BB//8)*(AA//2)<2**63
def project(x):return rdiv(np.einsum('cxoi,cxsir->csor',Qh,x[ids]),BB)
def qadj(y):
 out=np.empty((N,4,3,y.shape[-1]),dtype='int64')
 out[ids]=rdiv(np.einsum('cxoi,csor->cxsir',Qh,y),BB)
 return out
def Lint(X,Y):
 W=[rdiv((4*2592-1)*a,2592) for a in (X,Y)]
 Ix=np.eye(4,dtype='int64')
 for a,G in enumerate(gam):
  for zz,shift in enumerate((dest[a],prev[a])):
   u=Ui[a] if zz==0 else Ui[a,shift].transpose(0,2,1)
   g=Ix+(1 if zz else -1)*G
   m=np.asarray(g.real,dtype='int64');n=np.asarray(g.imag,dtype='int64')
   x,y=[rdiv(np.einsum('xco,xuor->xucr',u,A[shift]),BB) for A in (X,Y)]
   a1=np.einsum('su,xucr->xscr',m,x);b1=np.einsum('su,xucr->xscr',n,y)
   a2=np.einsum('su,xucr->xscr',m,y);b2=np.einsum('su,xucr->xscr',n,x)
   W[0]-=rdiv(a1-b1,2);W[1]-=rdiv(a2+b2,2)
 return [w+qadj(project(a)) for w,a in zip(W,(X,Y))]
ep=[ix((0,1,0,0)),ix((0,2,0,0))]
V=D0['V'];Z=D0['Z']; ez=np.eye(24,dtype='int64').reshape(2,4,3,24)
Y=np.zeros((16,4,3,6),dtype='int64');Y[0,1,:,:3]=np.eye(3,dtype='int64')*AA;Y[0,2,:,3:]=np.eye(3,dtype='int64')*AA
def sumsqr(a):
 assert np.max(abs(a))<2**40
 return sum(int(v)*int(v) for v in a.flat)
def certify(t,rr,fn):
 x=np.rint(t.real*AA).astype('int64'); y=np.rint(t.imag*AA).astype('int64')
 assert max(np.max(abs(x)),np.max(abs(y)))<AA//2
 assert sumsqr(x)+sumsqr(y)<(fn*AA)**2
 a,b=Lint(x,y)
 aw=a-rr
 print("integer residual measured",sumsqr(aw)+sumsqr(b),np.max(abs(aw)),np.max(abs(b)),flush=True)
 assert sumsqr(aw)+sumsqr(b)< (4500)**2 
 # Outer sum-round precision bound (d rows × r columns × 2 real/imag), sqrt<1000.
 # <=8 rounded Wilson dot/projector errors + onsite and Q two-stage <10 per entry,
 # or conservative 14/A. Coeff perturb .5/B per 3x3 entry, ||Qhat-Q||<=13.5/B.
 er=F(4500,AA)+F(14000,AA)+F(41*fn,BB)
 return F(er,F(47,100)),x,y
full=np.zeros(V.shape,dtype='int64');full[ep]=ez*AA
ev,xv,yv=certify(V,full,2)
# Qt rounded RHS vs exact adds <= 14/B ||Y||F + .5*sqrt(2*15552*6)/A.
es,xz,yz=certify(Z,qadj(Y),2);es+= (F(42,BB)+F(250,AA))/F(47,100)
print('directed Frobenius source/endpoint inverse error',float(ev),float(es))
def dyt(x,y):return (x+1j*y)/AA
K=dyt(xv,yv)[ep].reshape(24,24)
T=dyt(xz,yz)[ep].reshape(24,6)
Bq=dyt(project(xv),project(yv))[0].reshape(12,24)
def fracnorm(r,i):
 return sum(F(float(x))**2+F(float(y))**2 for x,y in zip(r.flat,i.flat))
m,p=np.kron(minus[1],eye),np.kron(plus[1],eye)
P=np.block([[m,np.zeros_like(m)],[np.zeros_like(p),p]]);R=np.eye(24)-P
def mm(a,b):return np.einsum('ik,kj->ij',a,b,optimize=False)
# P, R exactly dyadic signed selectors. Products contain at most two nonzero dyadic entries per row;
# arithmetic is exact in the mantissa with these candidate denominators.
Kc=mm(R,mm(K,P));Tc=mm(R,T);Bc=mm(Bq,P)
for A,t,e in [(Kc,F(4,100),ev),(Tc,F(11,100),es),(Bc,F(15,100),ev+F(200,AA)+F(28,BB))]:
 assert fracnorm(A.real,A.imag)<(t-e)**2
print('PASS exact native projected edge contraction ||Kc||<.04, B<.15, T<.11')
f=[ix((3,3,3,4)),ix((3,3,3,5))]
V2=np.load('actual_tenth.npz')['V2'];rhs=np.zeros(V2.shape,dtype='int64');rhs[f]=ez*AA
evf,x2,y2=certify(V2,rhs,2)
m2,p2=np.kron(minus[3],eye),np.kron(plus[3],eye)
P2=np.block([[m2,np.zeros_like(m2)],[np.zeros_like(p2),p2]]);R2=np.eye(24)-P2
Ua=dyt(xv,yv);Ub=dyt(x2,y2)
Sz= dyt(xz,yz)
B2=mm(dyt(project(x2),project(y2))[0].reshape(12,24),P2);T2=mm(R2,Sz[f].reshape(24,6))
K22=mm(R2,mm(Ub[f].reshape(24,24),P2))
K12=mm(R,mm(Ub[ep].reshape(24,24),P2)); K21=mm(R2,mm(Ua[f].reshape(24,24),P))
for title,v,e in [('B2',B2,evf+F(200,AA)+F(28,BB)),('T2',T2,es),('K22',K22,evf),('K12',K12,evf),('K21',K21,ev)]:
 fn=fracnorm(v.real,v.imag)
 print('directed original',title,float(fn)**.5,float(e),flush=True)
def n64(M):
 if M.shape[1]>M.shape[0]:M=M.conj().T
 a=np.rint(M.real*D).astype('int64').astype(object)
 b=np.rint(M.imag*D).astype('int64').astype(object)
 assert np.max(abs(M-(np.asarray(a,dtype=float)+1j*np.asarray(b,dtype=float))/D))==0
 X=a.T@a+b.T@b;Y=a.T@b-b.T@a
 for _ in range(5):X,Y=X@X-Y@Y,X@Y+Y@X
 assert np.trace(Y)==0
 return F(int(np.trace(X)),D**64)
from math import exp,log
D=4*AA
for title,v,e,t in [('B2',B2,evf+F(200,AA)+F(28,BB),F('.00558')),('T2',T2,es,F('.00459')),('K22',K22,evf,F('.01218')),('K12',K12,evf,F('.00084')),('K21',K21,ev,F('.00084'))]:
 fn=n64(v)
 print('strict original far',title,exp((log(fn.numerator)-log(fn.denominator))/64),float(e),float(t),flush=True)
 assert fn<(t-e)**64
g=[ix((3,3,2,4)),ix((3,3,2,5))]
V3=np.load('actual_join.npz')['V2'];rhs3=np.zeros(V3.shape,dtype='int64');rhs3[g]=ez*AA
e3,x3,y3=certify(V3,rhs3,2)
Ug=dyt(x3,y3)
B3=mm(dyt(project(x3),project(y3))[0].reshape(12,24),P2);T3=mm(R2,Sz[g].reshape(24,6))
K33=mm(R2,mm(Ug[g].reshape(24,24),P2))
K13=mm(R,mm(Ug[ep].reshape(24,24),P2)); K31=mm(R2,mm(Ua[g].reshape(24,24),P))
K23=mm(R2,mm(Ug[f].reshape(24,24),P2)); K32=mm(R2,mm(Ub[g].reshape(24,24),P2))
for title,v,e,t in [('B3',B3,e3+F(200,AA)+F(28,BB),F('.00634')),('T3',T3,es,F('.00482')),('K33',K33,e3,F('.012')),('K13',K13,e3,F('.00097')),('K31',K31,ev,F('.00097')),
 ('Kpair',np.block([[K22,K23],[K32,K33]]),evf+e3,F('.04517')),
 ('K1pair',np.hstack([K12,K13]),evf+e3,F('.00127')),('Kpair1',np.vstack([K21,K31]),ev,F('.00127'))]:
 fn=n64(v)
 print('strict original joint',title,exp((log(fn.numerator)-log(fn.denominator))/64),float(e),float(t),flush=True)
 assert fn<(t-e)**64
for j,M,e in [(2,K22,evf),(3,K33,e3)]:
 vv=[]
 for k in range(3):
  x,y,z=np.eye(3,dtype='int64')[k];R0=np.array([[0,-z,y],[z,0,-x],[-y,x,0]],dtype='int64')
  DX=np.zeros((24,24),dtype=complex)
  DX[:12,12:]=-2*np.kron(minus[3],R0);DX[12:,:12]=2*np.kron(plus[3],R0)
  vv.append(F(float(np.trace(mm(M,DX)).real)))
 print('strict original joint slope',j,list(map(float,vv)),float(48*e),flush=True)
 assert sum(x*x for x in vv)<(F('.0006')-48*e)**2
y4=[ix((3,3,4,4)),ix((3,3,4,5))]
V4=np.load('actual_fourth_star.npz')['V2'];rhs4=np.zeros(V4.shape,dtype='int64');rhs4[y4]=ez*AA
e4,x4,y4v=certify(V4,rhs4,2)
Uh=dyt(x4,y4v)
B4=mm(dyt(project(x4),project(y4v))[0].reshape(12,24),P2);T4=mm(R2,Sz[y4].reshape(24,6))
K44=mm(R2,mm(Uh[y4].reshape(24,24),P2))
K14=mm(R,mm(Uh[ep].reshape(24,24),P2)); K41=mm(R2,mm(Ua[y4].reshape(24,24),P))
K24=mm(R2,mm(Uh[f].reshape(24,24),P2)); K42=mm(R2,mm(Ub[y4].reshape(24,24),P2))
K34=mm(R2,mm(Uh[g].reshape(24,24),P2)); K43=mm(R2,mm(Ug[y4].reshape(24,24),P2))
for title,v,e,t in [('B4',B4,e4+F(200,AA)+F(28,BB),F('.00636')),('T4',T4,es,F('.00483')),('K44',K44,e4,F('.01198')),('K14',K14,e4,F('.00097')),('K41',K41,ev,F('.00097')),
 ('Kstar',np.block([[K22,K23,K24],[K32,K33,K34],[K42,K43,K44]]),evf+e3+e4,F('.0581')),
 ('K1star',np.hstack([K12,K13,K14]),evf+e3+e4,F('.00155')),('Kstar1',np.vstack([K21,K31,K41]),ev,F('.00155'))]:
 fn=n64(v)
 print('strict original fourth',title,exp((log(fn.numerator)-log(fn.denominator))/64),float(e),float(t),flush=True)
 assert fn<(t-e)**64
vs=[]
for k in range(3):
 x,y,z=np.eye(3,dtype='int64')[k];R0=np.array([[0,-z,y],[z,0,-x],[-y,x,0]],dtype='int64')
 DX=np.zeros((24,24),dtype=complex);DX[:12,12:]=-2*np.kron(minus[3],R0);DX[12:,:12]=2*np.kron(plus[3],R0)
 vs.append(F(float(np.trace(mm(K44,DX)).real)))
assert sum(v*v for v in vs)<(F('.0006')-48*e4)**2
print('strict original fourth slope',list(map(float,vs)),float(48*e4),flush=True)
j5=[ix((3,4,3,3)),ix((3,5,3,3))]
V5=np.load('actual_fifth_edge.npz')['V2'];F5=np.zeros(V5.shape,dtype='int64');F5[j5]=ez*AA
e5,x5,y5=certify(V5,F5,2)
Uv=dyt(x5,y5)
ps=[P,P2,P2,P2,P];rs=[R,R2,R2,R2,R];np0=[ep,f,g,y4,j5];vs0=[Ua,Ub,Ug,Uh,Uv];ee=[ev,evf,e3,e4,e5]
MS=[[mm(rs[i],mm(vs0[j][np0[i]].reshape(24,24),ps[j]))for j in range(5)]for i in range(5)]
def block(a,b):return np.block([[MS[i][j]for j in b]for i in a])
B5=mm(dyt(project(x5),project(y5))[0].reshape(12,24),P);T5=mm(R,Sz[j5].reshape(24,6))
off=[('B5',B5,e5+F(200,AA)+F(28,BB),F('.00559')),('T5',T5,es,F('.00553'))]
for label,i,j,q in [('K55',[4],[4],'.01218'),('K15',[0],[4],'.00026'),('K51',[4],[0],'.00026'),('Kstar',[1,2,3,4],[1,2,3,4],'.05952'),('K1star',[0],[1,2,3,4],'.00158'),('Kstar1',[1,2,3,4],[0],'.00158'),('Kstar_j',[1,2,3],[4],'.01576'),('Kj_star',[4],[1,2,3],'.01576')]:
 off.append((label,block(i,j),sum(ee[q0]for q0 in j),F(q)))
for label,X,q,t in off:
 v=n64(X); print('strict actual fifth',label,exp((log(v.numerator)-log(v.denominator))/64),float(q),float(t),flush=True)
 assert v<(t-q)**64
 if label in ('Kstar_j','Kj_star'):assert v>24*(F('.0148')+q)**64
vec=[]
for k in range(3):
 x,y,z=np.eye(3,dtype='int64')[k];R0=np.array([[0,-z,y],[z,0,-x],[-y,x,0]],dtype='int64')
 DX=np.zeros((24,24),dtype=complex)
 DX[:12,12:]=-2*np.kron(minus[1],R0);DX[12:,:12]=2*np.kron(plus[1],R0)
 vec.append(F(float(np.trace(mm(MS[4][4],DX)).real)))
assert sum(q*q for q in vec)<(F('.0006')-48*e5)**2
print('fifth trace native',list(map(float,vec)),float(48*e5),flush=True)

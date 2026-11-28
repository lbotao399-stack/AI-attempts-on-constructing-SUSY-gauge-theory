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
# Projected Neumann degree 2n; no repeated contraction using full K.
N=8;eta=F(8,100)
err=F(15,100)*F(11,100)*2*eta**N/(1-eta)
assert err<F(7,10**11)
print('PASS projected Neumann source tail',float(err))
from math import factorial
nW=224; Lw=96
tail=F(Lw)**nW/factorial(nW)*F(1,2**Lw)/(1-F(Lw,nW+1))
assert tail<F(421,10**18)
degreeR=4*N+8;degree=degreeR+nW-1
assert degreeR==40 and degree==263
assert (degree//2+1)*21*42==116424
assert 21*21*42==18522
print('PASS Wilson radial positive tail <4.21e-16; mixed-degree cubature 116424 nodes, Wilson-exact radial 18522')
N=6**4
ep2=[ix((3,4,3,3)),ix((3,5,3,3))]
U2=np.load('actual_second.npz')['V2'];full2=np.zeros(U2.shape,dtype='int64');full2[ep2]=ez*AA
ew,xw,yw=certify(U2,full2,2)
print('second original integer residual inverse margin',float(ew))
D=4*AA
def norm_power(M):
 a=np.rint(M.real*D).astype('int64').astype(object)
 b=np.rint(M.imag*D).astype('int64').astype(object)
 assert np.max(abs(M-(np.asarray(a,dtype=float)+1j*np.asarray(b,dtype=float))/D))==0
 X=a.T@a+b.T@b;Y=a.T@b-b.T@a
 for _ in range(3): X,Y=X@X-Y@Y,X@Y+Y@X
 assert np.trace(Y)==0
 return F(int(np.trace(X)),D**16)
V2=dyt(xw,yw)
K22=mm(R,mm(V2[ep2].reshape(24,24),P))
K12=mm(R,mm(V2[ep].reshape(24,24),P))
K21=mm(R,mm(dyt(xv,yv)[ep2].reshape(24,24),P))
T2=mm(R,dyt(xz,yz)[ep2].reshape(24,6))
B2=mm(dyt(project(xw),project(yw))[0].reshape(12,24),P)
for k,A,error,t in [
 ('K22',K22,ew,F(14,1000)),('K12',K12,ew,F(28,100000)),('K21',K21,ev,F(28,100000)),
 ('T2',T2,es,F(58,10000)),('B2',B2,ew+F(200,AA)+F(28,BB),F(6,1000))]:
 v=norm_power(A)
 print('actual directed projected bound candidate',k,float(v)**(1/16),float(error),float(t))
 assert v<(t-error)**16
ep3=[ix((3,4,2,3)),ix((3,5,2,3))]
U3=np.load('actual_third.npz')['V2'];full3=np.zeros(U3.shape,dtype='int64');full3[ep3]=ez*AA
eu,xu,yu=certify(U3,full3,2)
V1=dyt(xv,yv);V3=dyt(xu,yu);Z0=dyt(xz,yz)
proj=lambda a,e: mm(R,mm(a[e].reshape(24,24),P))
Kgg=np.block([[proj(V2,ep2),proj(V3,ep2)],[proj(V2,ep3),proj(V3,ep3)]])
K1g=np.hstack([proj(V2,ep),proj(V3,ep)])
Kg1=np.vstack([proj(V1,ep2),proj(V1,ep3)])
Tg=np.vstack([mm(R,Z0[e].reshape(24,6)) for e in (ep2,ep3)])
Bg=np.hstack([B2,mm(dyt(project(xu),project(yu))[0].reshape(12,24),P)])
for k,A,err,t in [('Kgg',Kgg,ew+eu,F(51,1000)),('K1g',K1g,ew+eu,F(47,100000)),('Kg1',Kg1,ev,F(47,100000)),('Tg',Tg,es,F(83,10000)),('Bg',Bg,ew+eu+2*(F(200,AA)+F(28,BB)),F(89,10000))]:
 v=norm_power(A)
 print('directed shared block',k,float(v)**(1/16),float(err),float(t),flush=True)
 assert v<(t-err)**16
ep4=[ix((3,4,4,3)),ix((3,5,4,3))]
U4=np.load('actual_fourth.npz')['V2'];full4=np.zeros(U4.shape,dtype='int64');full4[ep4]=ez*AA
ef,xf,yf=certify(U4,full4,2)
V4=dyt(xf,yf)
eps=[ep2,ep3,ep4]
vs=[V2,V3,V4]
Kall=np.block([[proj(v,e) for v in vs] for e in eps])
K11g=np.hstack([proj(v,ep) for v in vs])
Kg11=np.vstack([proj(V1,e) for e in eps])
T4=np.vstack([Tg,mm(R,Z0[ep4].reshape(24,6))])
B4=np.hstack([Bg,mm(dyt(project(xf),project(yf))[0].reshape(12,24),P)])
def n64(M):
 if M.shape[1]>M.shape[0]:M=M.conj().T
 a=np.rint(M.real*D).astype('int64').astype(object)
 b=np.rint(M.imag*D).astype('int64').astype(object)
 assert np.max(abs(M-(np.asarray(a,dtype=float)+1j*np.asarray(b,dtype=float))/D))==0
 X=a.T@a+b.T@b;Y=a.T@b-b.T@a
 for _ in range(5):X,Y=X@X-Y@Y,X@Y+Y@X
 assert np.trace(Y)==0
 return F(int(np.trace(X)),D**64)
for k,A,err,t in [
 ('Kgg4',Kall,ew+eu+ef,F(581,10000)),('K1g4',K11g,ew+eu+ef,F(485,1000000)),('Kg14',Kg11,ev,F(470,1000000)),
 ('Tg4',T4,es,F(1,100)),('Bg4',B4,ew+eu+ef+3*(F(200,AA)+F(28,BB)),F(1,100))]:
 v=n64(A)
 print('directed measured fourth group',k,float(v)**(1/64),float(err),float(t),flush=True)
 assert v<(t-err)**64
def n256(M):
 if M.shape[1]>M.shape[0]:M=M.conj().T
 a=np.rint(M.real*D).astype('int64').astype(object)
 b=np.rint(M.imag*D).astype('int64').astype(object)
 assert np.max(abs(M-(np.asarray(a,dtype=float)+1j*np.asarray(b,dtype=float))/D))==0
 X=a.T@a+b.T@b;Y=a.T@b-b.T@a
 for _ in range(7):X,Y=X@X-Y@Y,X@Y+Y@X
 assert np.trace(Y)==0
 return F(int(np.trace(X)),D**256)
for k,A,err,t in [('Tg4-tight',T4,es,F(979,100000)),('Bg4-tight',B4,ew+eu+ef+3*(F(200,AA)+F(28,BB)),F(984,100000))]:
 v=n256(A)
 from math import exp,log
 print('directed strong fourth bound',k,exp((log(v.numerator)-log(v.denominator))/256),float(err),float(t),flush=True)
 assert v<(t-err)**256
ep5=[ix((3,3,4,5)),ix((3,3,5,5))]
U5=np.load('actual_fifth.npz')['V2'];F5=np.zeros(U5.shape,dtype='int64');F5[ep5]=ez*AA
e5,x5,y5=certify(U5,F5,2)
V5=dyt(x5,y5)
m5,p5=np.kron(minus[2],eye),np.kron(plus[2],eye)
P5=np.block([[m5,np.zeros_like(m5)],[np.zeros_like(p5),p5]]);R5=np.eye(24)-P5
ps=[P,P,P,P,P5];rs=[R,R,R,R,R5];eps=[ep,ep2,ep3,ep4,ep5];vs=[V1,V2,V3,V4,V5]
KS=[[mm(rs[i],mm(vs[j][eps[i]].reshape(24,24),ps[j])) for j in range(5)] for i in range(5)]
B5=mm(dyt(project(x5),project(y5))[0].reshape(12,24),P5)
T5=mm(R5,Z0[ep5].reshape(24,6))
from math import exp,log
def value(v,k=64):
 return exp((log(v.numerator)-log(v.denominator))/k)
def get(I,J):return np.block([[KS[i][j] for j in J] for i in I])
E=[ev,ew,eu,ef,e5]
proof=[('B5',B5,e5+F(200,AA)+F(28,BB),F('.00684'),256),('T5',T5,es,F('.0053'),256)]
for i in range(1,5):
 proof += [(str(i)+'diag',KS[i][i],E[i],F('.0123'),64)]
 other=[j for j in range(5) if i!=j]
 for K1,J1 in [([i],other),(other,[i])]:
  proof += [(f'{K1},{J1}',get(K1,J1),sum(E[j] for j in J1),[0,F('.0545'),F('.044'),F('.044'),F('.0054')][i],64)]
proof += [('cross 1,5',KS[0][4],e5,F('.0011'),64),('cross 5,1',KS[4][0],ev,F('.0011'),64)]
proof += [('cross g,5',get([1,2,3],[4]),e5,F('.0055'),64),('cross 5,g',get([4],[1,2,3]),sum(E[1:4]),F('.0055'),64)]
proof += [('all K',get(list(range(5)),list(range(5))),sum(E),F('.0583'),64)]
for k,A,e,t,n in proof:
 v=(n256 if n==256 else n64)(A)
 print('fifth directed',k,value(v,n),float(e),float(t),flush=True)
 assert v<(t-e)**n
ep6=[ix((3,3,1,1)),ix((3,3,2,1))]
U6=np.load('actual_sixth.npz')['V2']; F6=np.zeros(U6.shape,dtype='int64');F6[ep6]=ez*AA
e6,x6,y6=certify(U6,F6,2);V6=dyt(x6,y6)
ps+=[P5];rs+=[R5];eps+=[ep6];vs+=[V6]; E+=[e6]
KS=[[mm(rs[i],mm(vs[j][eps[i]].reshape(24,24),ps[j])) for j in range(6)] for i in range(6)]
B6=mm(dyt(project(x6),project(y6))[0].reshape(12,24),P5);T6=mm(R5,Z0[ep6].reshape(24,6))
proof=[('B6',B6,e6+F(200,AA)+F(28,BB),F('.0069'),256),('T6',T6,es,F('.0053'),256)]
for i in range(1,6):
 proof += [(str(i)+'diag',KS[i][i],E[i],F('.0123'),64)]
 other=[j for j in range(6) if i!=j]
 for I1,J1 in [([i],other),(other,[i])]:
  proof += [(f'{I1},{J1}',get(I1,J1),sum(E[j] for j in J1),[0,F('.055'),F('.0445'),F('.0445'),F('.006'),F('.006')][i],64)]
proof += [('all K6',get(list(range(6)),list(range(6))),sum(E),F('.059'),64)]
proof += [('cross 1,6',KS[0][5],e6,F('.00112'),64),('cross 6,1',KS[5][0],ev,F('.00112'),64)]
proof += [('cross g,6',get([1,2,3],[5]),e6,F('.0056'),64),('cross 6,g',get([5],[1,2,3]),sum(E[1:4]),F('.0056'),64)]
proof += [('cross 5,6',KS[4][5],e6,F('.00273'),64),('cross 6,5',KS[5][4],e5,F('.00273'),64)]
for k,A,e,t,n in proof:
 v=(n256 if n==256 else n64)(A)
 print('sixth directed',k,value(v,n),float(e),float(t),flush=True)
 assert v<(t-e)**n
for i,word in [(0,'seventh'),(5,'eighth')]:
 n=[ix((i,3,1,3)),ix((i,3,2,3))]
 U=np.load('actual_'+word+'.npz')['V2']; FF=np.zeros(U.shape,dtype='int64');FF[n]=ez*AA
 le,xl,yl=certify(U,FF,2)
 ps+=[P5];rs+=[R5];eps+=[n];vs+=[dyt(xl,yl)];E+=[le]
 if i==0:baseB=mm(dyt(project(xl),project(yl))[0].reshape(12,24),P5)
 else:Bh=np.hstack([baseB,mm(dyt(project(xl),project(yl))[0].reshape(12,24),P5)])
Th=np.vstack([mm(R5,Z0[e].reshape(24,6)) for e in eps[-2:]])
KS=[[mm(rs[i],mm(vs[j][eps[i]].reshape(24,24),ps[j])) for j in range(8)] for i in range(8)]
proof=[('Bh',Bh,sum(E[6:])+2*(F(200,AA)+F(28,BB)),F('.00929'),256),('Th',Th,es,F('.008'),256)]
old=list(range(6));gh=list(range(1,6));hn=[6,7]
for label,i,j,t in [('old,h',old,hn,'.00653'),('h,old',hn,old,'.00653'),('h,h',hn,hn,'.0454'),('e1,h',[0],hn,'.00195'),('h,e1',hn,[0],'.00195'),('gh,h',gh,hn,'.00653'),('h,gh',hn,gh,'.00653')]:
 proof.append((label,get(i,j),sum(E[k] for k in j),F(t),64))
for i in range(1,6):
 other=[j for j in range(8) if i!=j]
 for I1,J1 in [([i],other),(other,[i])]:
  proof += [(f'eight {I1},{J1}',get(I1,J1),sum(E[j] for j in J1),[0,F('.056'),F('.046'),F('.046'),F('.008'),F('.008')][i],64)]
for k,A,e,t,n in proof:
 v=(n256 if n==256 else n64)(A)
 print('correlated directed',k,value(v,n),float(e),float(t),flush=True)
 assert v<(t-e)**n
for k,AA0,err,t in [
 ('B7',Bh[:,:24],E[6]+F(200,AA)+F(28,BB),F('.008')),
 ('B8',Bh[:,24:],E[7]+F(200,AA)+F(28,BB),F('.008')),
 ('T7',Th[:24],es,F('.007')),('T8',Th[24:],es,F('.007'))]:
 v=n256(AA0)
 print('new single-column certified candidate',k,value(v,256),float(err),float(t),flush=True)
 assert v<(t-err)**256
proof=[
 ('B7tight',Bh[:,:24],E[6]+F(200,AA)+F(28,BB),F('.00643'),256),
 ('B8tight',Bh[:,24:],E[7]+F(200,AA)+F(28,BB),F('.00687'),256),
 ('T7tight',Th[:24],es,F('.00492'),256),('T8tight',Th[24:],es,F('.00632'),256),
]
for i,a,c in [(6,F('.00167'),F('.0036')),(7,F('.00112'),F('.0058'))]:
 for I,J,v in [([0],[i],a),([i],[0],a),([1,2,3,4,5],[i],c),([i],[1,2,3,4,5],c)]:
  proof.append((f'aniso cross{i}:{I},{J}',get(I,J),sum(E[t] for t in J),v,64))
for k,A,e,t,n in proof:
 v=(n256 if n==256 else n64)(A)
 print('aniso certified',k,value(v,n),float(e),float(t),flush=True)
 assert v<(t-e)**n
n9=[ix((0,3,1,4)),ix((0,3,2,4))]
U9=np.load('actual_ninth.npz')['V2']; FF=np.zeros(U9.shape,dtype='int64');FF[n9]=ez*AA
e9,x9,y9=certify(U9,FF,2)
ps+=[P5];rs+=[R5];eps+=[n9];vs+=[dyt(x9,y9)];E+=[e9]
B9=mm(dyt(project(x9),project(y9))[0].reshape(12,24),P5)
T9=mm(R5,Z0[n9].reshape(24,6))
K9=[[mm(rs[i],mm(vs[j][eps[i]].reshape(24,24),ps[j])) for j in range(9)] for i in range(9)]
def nget(I,J):return np.block([[K9[i][j] for j in J] for i in I])
proof=[('B9',B9,e9+F(200,AA)+F(28,BB),F('.00830'),256),('T9',T9,es,F('.006'),256),('K99',K9[8][8],e9,F('.013'),64)]
for (u,v,t) in [([0],[8],'.0026'),([8],[0],'.0026'),([1,2,3,4,5],[8],'.0031'),([8],[1,2,3,4,5],'.0031'),(list(range(6)),[6,7,8],'.009'),([6,7,8],list(range(6)),'.009'),([6,7,8],[6,7,8],'.065')]:
 proof += [(f'K{u},{v}',nget(u,v),sum(E[i] for i in v),F(t),64)]
for i in range(1,6):
 other=[j for j in range(9) if i!=j]
 for I,J in [([i],other),(other,[i])]:
  proof.append((f'nine{i} {I},{J}',nget(I,J),sum(E[j] for j in J),[0,F('.057'),F('.047'),F('.047'),F('.009'),F('.009')][i],64))
for k,A,e,t,n in proof:
 v=(n256 if n==256 else n64)(A)
 print('directed nine',k,value(v,n),float(e),float(t),flush=True)
 assert v<(t-e)**n
# Exact origin first-order trace of current endpoint-local real adjoint rotation generators.
# Diagonal-spin basis P+/P- on axis2 is real dyadic. All trace contractions exact.
for i in (6,7,8):
 Di=K9[i][i]
 assert n64(Di)<(F('.013')-E[i])**64
 gg=[]
 for a in range(3):
  x,y,z=np.eye(3,dtype='int64')[a]
  R0=np.array([[0,-z,y],[z,0,-x],[-y,x,0]],dtype='int64')
  DX=np.zeros((24,24),dtype=complex)
  DX[:12,12:]=-2*np.kron(minus[2],R0);DX[12:,:12]=2*np.kron(plus[2],R0)
  Di2=mm(Di,DX)
  gg.append(F(float(np.trace(Di2).real)))
 assert sum(a*a for a in gg)<(F('.0006')-48*E[i])**2
 print('projected native log slope vector',i,list(map(float,gg)),flush=True)
Bh9=np.hstack([Bh,B9]);Th9=np.vstack([Th,T9])
for k,A,err,t in [
 ('BH9',Bh9,sum(E[6:])+3*(F(200,AA)+F(28,BB)),F('.013')),
 ('TH9',Th9,es,F('.0105'))]:
 v=n256(A);print(k,value(v,256),float(err),float(t),flush=True);assert v<(t-err)**256
for I,J in [([8],list(range(8))),(list(range(8)),[8])]:
 k=nget(I,J); e=sum(E[j] for j in J)
 vv=n64(k); print('new true conditioned cross for ninth',value(vv,64),float(e),flush=True);assert vv<(F('.048')-e)**64
g=[1,2,3]; other=[0,4,5,7] # actual seven-sphere e8 roster, remaining e7/e9 frozen
for u,v,t in [(g,g,'.0581'),(g,other,'.022'),(other,g,'.022')]:
 mat=nget(u,v); e=sum(E[i] for i in v); zz=n64(mat)
 print('g-native-partition actual Gram',u,v,value(zz,64),float(e),t,flush=True)
 assert zz<(F(t)-e)**64
for i in g:
 ax=1
 mat=K9[i][i]; vals=[]
 for k in range(3):
  x,y,z=np.eye(3,dtype='int64')[k]
  R0=np.array([[0,-z,y],[z,0,-x],[-y,x,0]],dtype='int64')
  DX=np.zeros((24,24),dtype=complex)
  DX[:12,12:]=-2*np.kron(minus[ax],R0);DX[12:,:12]=2*np.kron(plus[ax],R0)
  vals.append(F(float(np.trace(mm(mat,DX)).real)))
 print('g-native-partition actual slope',i,list(map(float,vals)),flush=True)
 assert sum(v*v for v in vals)<(F('.0006')-48*E[i])**2

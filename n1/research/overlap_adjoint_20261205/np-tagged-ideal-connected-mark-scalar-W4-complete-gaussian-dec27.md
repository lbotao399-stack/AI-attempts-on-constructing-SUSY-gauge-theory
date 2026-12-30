# Controlled ideal all-mode connected axial mark, determinant scalar and tagged W4 contacts
27 December UTC. /root/944_ward_scope, OpenAI Codex. Research only; no score/repository write. Exact donor determinant 99ccc444c8cc938df7160bc6f07061d8c77ef898 (3)–(8); prior executable `np-tagged-rectangular-ideal-occupied-marked-phase-complete-gaussian-dec27.md`. npcoef's full unmasked phase transfer and W4 calculations are separate. Exact complete inline prototype below.

Same controlled fine2^4 AP spin, coarse one spin block, periodic rooted Gaussian gauge H=d1^Td1+Q^TQ, all49 live directions, record-aware grade1 and covariance-contracted grade2. Ideal short predicate ≤3 active/path vertices, constant free kernels fixed background; not native donor cover/guard/flags. Fine F=x0, occupied source phase Π_η=e^{iηF}Πe^{-iηF}, root map and coarse reference fixed.

## 1. Scalar and connected marked two-slot graph
Exact compressed inverse rows give M_oblique=Π A_F† G A_F. Donor determinant(8) scalar for the offdiagonal occupied source D'=i(1−Π)FΠ is b_det=Tr(M_oblique D'); internal occupied trace has been removed. The rectangular phase graph derivative is as prior. For the *single charged ideal block*, choose positive modulus amplitude A=√det Z, normalized to A0=1 (not claiming this is the complete physical paired Majorana Pfaffian). Then b_abs=∂η log A=1/2 Tr(G Z_m) and Re b_det=b_abs in the same phase convention; verify exact graph+scalar identities before averaging. First gauge grade a1=.5Tr(G0 Z1). For normalized averaged graph W2=E[A Y]/E A, source derivative = E[A(Y_m+bY)]/EA − E[AY] E[Ab]/(EA)². At covariance degree2, with centered Gaussian and Y0=0, the coefficient is E[Y_m2]+E[a1 Y_m1]+E[b1 Y1], where all scalar/graph products retain union tags. This does not set b0 to zero by assumption; its disconnected contribution cancels exactly.

Executed: scalar modulus vs determinant real-part residual tree 1.66e−17, first gauge degree 1.51e−17. a1 maximum3.46e−17, b_abs1 max1.86e−18, b_det1 max3.69e−17. Thus scalar covariance correction norm3.65e−18 (tested numerical zero in this controlled geometry). Connected marked full/short/long equal preceding marked graph values: full axis0 +.00100859581i; short+.154021097244i, long−.1530125014i, transverse short+.005549119507i canceled by long. This does not justify vanishing scalar correction in an arbitrary actual tensor domain, where source/phase/color normalization must be kept.

## 2. Tagged connected four-slot and double contraction
Let α(Y)=Σ_{p,h}Y_ph e_p∧h_h in ordered two-particle/two-hole exterior frame e1,e2,h1,h2. The wedge coefficient α(A)α(B) is −Σ ε_pq ε_hk A_ph B_qk. At weak degree2 the connected coefficient is W4=.5 E[α(Y1)²]; marked derivative is E[α(Y1)α(Y_m1)]. This follows from taking log of the normalized scalar-weighted source polynomial. Constant graph/source factors and scalar b0 cancel in the connected pair subtraction. The complete tag-aware Gaussian covariance is used, not an averaged graph squared.

Single charged block numerical:
* W4 full .15346528406670373, ideal short .04352356175271174, long .10994172231399199.
* Marked derivative W4 full ~1.5e−17, short +2.1926935958e−6 i, long −2.1926935958e−6 i.
Thus even the connected marked four-slot full cancellation does not imply short or long cancellation.

Explicit coarse annihilator test B=adjoint(Ym0/i) from the paired ideal tree source graph (one coarse point has no literal nonconstant coarse F, so this is a controlled effective annihilator, NOT physical uniform axial generator). Exact Fock contraction:
    D_B D_C²/2 Ψ = D_{Tr(B C) C−C B C} Ψ ,
with filled occupied plus slots. Independent **exact integer** oracle: C=[[2,3],[5,7]], B=[[11,13],[17,19]], Tr(BC)=271, D=[[-19,13],[17,-11]]. Actual four-slot anticommutator calculation on filled slots 2,3 yields sparse coefficients {5:-13,6:11,9:-19,10:17}, exactly D_D Ψ. This fixes sign. After covariance sum and support projection, axis0 reads:
* single charged Tr(B C)C−C B C full .023232774626508922, short .006588937083022565, long .016643837543486358.
* if full ideal Cartan ± charge conjugate pair viewed in common spin frame with neutral zero, color trace cancels exactly per common support because C1 changes sign and B color identity. Exchange contribution per charged block −E(C1 B C1) full .011616387313254435, short .004069351569422913, long .007547035743831522.
The latter uses explicit controlled color algebra, not a completed full SU(2) multi-color gauge integration. Keep trace term in any general source scheme until canceled there.

## 3. Independent direct connected finite check
At each exact unexpanded gauge direction sample build H,S, Π, Z,G,Y,Y_m and actual ideal A=√det Z/√det Z0, b_abs=.5Tr(G Z_m). Compute unnormalized moments (A,AY,Ab,A(Y_m+bY),A W4(U),A(W4_m+bW4)). For all49 covariance eigenmodes sum centered ±ε second differences, then form algebraically the normalized marked two-slot and connected marked four-slot derivative, subtracting wedge of normalized two-slot graph with marked two-slot graph. No support split used in this direct check. Errors vs complete tagged coefficient:
ε=.02,.01,.005:
two-slot 1.04226024e−5, 2.60575346e−6, 6.51531347e−7;
W4 derivative 5.47249195e−10, 1.36772737e−10, 3.41862638e−11.
Both expected O(ε²). This cross-checks scalar and connected source calculus for the actual controlled Gaussian model.

## Scope
This is the complete scalar+two-slot+four-slot ideal graph connected mark through degree2 in the declared single charged spin block and all49 Gaussian directions. The controlled B annihilator and ideal color trace toy are valid local exterior algebra diagnostics. It does not include the full actual native paired Majorana determinant phase, other gauge/source/W4 vertices, native true support/guard grouping, stationary weak endpoint, or physical finite κ. Its useful result is explicit nonzero separate support contributions and rigorous failure of inferring their cancellation from full unmasked readings, now including scalar and W4. No grade.

Exact executable ran inline read-only; no filesystem write claimed.
```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python - <<'PY'
import numpy as np,itertools as it,time
from scipy.linalg import eigh,block_diag
T0=time.time();N=2;V=16;nf=64;ng=4
co=list(it.product(range(2),repeat=4));ix={x:i for i,x in enumerate(co)}
I2=np.eye(2);z=np.zeros((2,2));pa=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
G=np.array([np.block([[z,1j*s],[-1j*s,z]]) for s in pa]+[np.block([[z,I2],[I2,z]])]);Ga=G[0]@G[1]@G[2]@G[3];I=np.eye(4);pp=(I+Ga)/2;pm=(I-Ga)/2
fp=np.where(np.tile(np.diag(pp).real,V)>.5)[0];gm=np.where(np.diag(pm).real>.5)[0];GF=np.kron(np.eye(V),Ga);PM=np.kron(np.eye(V),pm)
def nb(x,a):
 y=list(x);y[a]=(y[a]+1)%2;return tuple(y),(-1 if x[a]==1 else 1)
original=[((0,0,0,0),0),((0,1,1,0),3)]
tree=set();seen={co[0]};queue=[co[0]]
for x in queue:
 for a in range(4):
  for s in [1,-1]:
   y,_=nb(x,a);edge=(x,a) if s==1 else (y,a)
   if y not in seen and edge not in original:tree.add(edge);seen.add(y);queue.append(y)
live=[(x,a) for x in co for a in range(4) if (x,a) not in tree];j={e:i for i,e in enumerate(live)}
B=np.zeros((96,len(live)));r=0
for x in co:
 for a,b in it.combinations(range(4),2):
  for edge,w in [((x,a),1),((nb(x,a)[0],b),1),((nb(x,b)[0],a),-1),((x,b),-1)]:
   if edge in j:B[r,j[edge]]+=w
  r+=1
Q=np.zeros((4,len(live)))
for edge,k in j.items():Q[edge[1],k]=1/16
Hg=B.T@B+Q.T@Q;C=np.linalg.inv(Hg)
print('gauge gap',min(np.linalg.eigvalsh(Hg)),flush=True)
def tag(x,a):return (1<<ix[x])|(1<<ix[nb(x,a)[0]])
def add(D,t,M):
 if t in D:D[t]+=M
 else:D[t]=M.copy()
def agg(D):return sum(D.values(),start=np.zeros_like(next(iter(D.values()))))
def jd(A):return [A[0].conj().T,{k:v.conj().T for k,v in A[1].items()},{k:v.conj().T for k,v in A[2].items()}]
# Contracted jets: constant fixed background; grade1 keyed by (Gaussian link, vertex support);
# grade2 already exact Gaussian expectation, keyed by union vertex support.
def jm(A,B):
 c0=A[0]@B[0];c1={};c2={}
 for k,a in A[1].items():add(c1,k,a@B[0])
 for k,b in B[1].items():add(c1,k,A[0]@b)
 for t,a in A[2].items():add(c2,t,a@B[0])
 for t,b in B[2].items():add(c2,t,A[0]@b)
 for (i,t),a in A[1].items():
  for (k,u),b in B[1].items():
   if abs(C[i,k])>1e-14:add(c2,t|u,C[i,k]*(a@b))
 return [c0,c1,c2]
H0=3*GF.copy();H1={};H2={}
for x in co:
 u=slice(4*ix[x],4*ix[x]+4)
 for a in range(4):
  y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);A=-.5*s*Ga@(I-G[a]);BB=-.5*s*Ga@(I+G[a]);H0[u,v]+=A;H0[v,u]+=BB
  if (x,a) in j:
   i=j[x,a];t=tag(x,a);h=np.zeros((nf,nf),complex);h[u,v]+=1j*A;h[v,u]-=1j*BB;H1[(i,t)]=h
   h=np.zeros((nf,nf),complex);h[u,v]-=.5*A;h[v,u]-=.5*BB;add(H2,t,C[i,i]*h)
ev,U=eigh(H0);f=(ev>0).astype(float);P0=U[:,f>0]@U[:,f>0].conj().T;d=ev[:,None]-ev[None,:];F=np.divide(f[:,None]-f[None,:],d,out=np.zeros_like(d),where=abs(d)>1e-9)
D=ev[:,None,None]-ev[None,None,:];F2=np.divide(F[:,:,None]-F[None,:,:],D,out=np.zeros((nf,nf,nf)),where=abs(D)>1e-9)
for i in range(nf):
 for k in np.flatnonzero(abs(ev[i]-ev)<1e-9):F2[i,:,k]=np.divide(-F[i],ev[i]-ev,out=np.zeros(nf),where=abs(ev[i]-ev)>1e-9)
HH={t:U.conj().T@a@U for t,a in H1.items()}
P1={t:U@(F*a)@U.conj().T for t,a in HH.items()};p2={t:F*(U.conj().T@a@U) for t,a in H2.items()}
for (i,t),a in HH.items():
 for (k,u),b in HH.items():
  if abs(C[i,k])>1e-14:add(p2,t|u,C[i,k]*np.einsum('ikj,ik,kj->ij',F2,a,b,optimize=True))
P2={t:U@a@U.conj().T for t,a in p2.items()}
expectedP11=np.zeros((nf,nf),complex)
for (i,t),a in P1.items():
 for (k,u),b in P1.items():expectedP11+=C[i,k]*(a@b)
print('P expected projector error',np.max(abs(agg(P2)-P0@agg(P2)-agg(P2)@P0-expectedP11)),'tag counts',len(P1),len(P2),'time',time.time()-T0,flush=True)
# root path S: all 384 paths, emit each active derivative index, quadratic variance of each path.
S0=np.zeros((ng,nf),complex);S1={};S2={};paths=[]
for x in co:
 for order in it.permutations(range(4)):
  h=[0]*4;t=1;indices=[]
  for a in order:
   if x[a]:
    if (tuple(h),a) in j:indices.append(j[tuple(h),a])
    h[a]+=1;t|=1<<ix[tuple(h)]
  m=np.zeros_like(S0);m[:,4*ix[x]:4*ix[x]+4]=I/96;paths.append((m,indices));S0+=m
  for i in indices:add(S1,(i,t),1j*m)
  if indices:add(S2,t,-.5*sum(C[i,k] for i in indices for k in indices)*m)
K=S0@(np.linalg.inv(PM+GF@P0)-np.eye(nf))@S0.conj().T;Pc=Ga@(np.linalg.inv(I+K)-pm)
assert np.max(abs(Pc@Pc-Pc))<1e-9
def parts(s,n):
 af=np.vstack([np.eye(nf)[fp] if n==0 else np.zeros((len(fp),nf)),s[gm]])
 a=np.vstack([s.conj().T[fp],I[gm] if n==0 else np.zeros((len(gm),ng))])
 return np.concatenate([af,a],axis=1),(I-Pc)@a.conj().T,a@Pc
r,m,nn=parts(S0,0);R=[r,{},{}];M=[m,{},{}];NN=[nn,{},{}]
for n,S in [(1,S1),(2,S2)]:
 for t,s in S.items():
  r,m,nn=parts(s,n);R[n][t]=r;M[n][t]=m;NN[n][t]=nn
QQ=[block_diag(P0,I-Pc),{t:block_diag(a,np.zeros((4,4))) for t,a in P1.items()},{t:block_diag(a,np.zeros((4,4))) for t,a in P2.items()}]
Z=jm(jm(R,QQ),jd(R));g0=np.linalg.inv(Z[0]);GG=[g0,{t:-g0@a@g0 for t,a in Z[1].items()},{t:-g0@a@g0 for t,a in Z[2].items()}]
print('Z record count',len(Z[1]),len(Z[2]),'time',time.time()-T0,flush=True)
for (i,t),a in Z[1].items():
 ag0=g0@a@g0
 for (k,u),b in Z[1].items():
  if abs(C[i,k])>1e-14:add(GG[2],t|u,C[i,k]*(ag0@b@g0))
Y=jm(jm(M,GG),NN);Y=[-Y[0],{t:-a for t,a in Y[1].items()},{t:-a for t,a in Y[2].items()}]
def read(a,m):return -np.trace(G[m][:2,2:].conj().T@a[:2,2:])/2
full=np.array([read(agg(Y[2]),m) for m in range(4)]);short=np.array([sum(read(a,m) for t,a in Y[2].items() if t.bit_count()<=3) for m in range(4)]);long=np.array([sum(read(a,m) for t,a in Y[2].items() if t.bit_count()>3) for m in range(4)])
print('all mode Y tag count',len(Y[1]),len(Y[2]),'Y2 norm',np.linalg.norm(agg(Y[2])),'full',full,'short',short,'long',long,'time',time.time()-T0,flush=True)
for k in sorted({t.bit_count() for t in Y[2]}):print('size',k,'count',sum(t.bit_count()==k for t in Y[2]),'read',[sum(read(a,m) for t,a in Y[2].items() if t.bit_count()==k) for m in range(4)])
assert np.max(abs(full-short-long))<1e-12
# Independent complete unmasked directional covariance check: use eigenmodes of C,
# exact unexpanded H,S,Y at ±eps along each sqrt-eigenvalue mode and compare mean coefficient.
def direct(e,amp):
 h=3*GF.copy()
 for x in co:
  u=slice(4*ix[x],4*ix[x]+4)
  for a in range(4):
   y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);c=amp[j[x,a]] if (x,a) in j else 0.
   h[u,v]+=-.5*s*np.exp(1j*e*c)*Ga@(I-G[a]);h[v,u]+=-.5*s*np.exp(-1j*e*c)*Ga@(I+G[a])
 ss=sum(m*np.exp(1j*e*sum(amp[i] for i in indices)) for m,indices in paths)
 e0,u=eigh(h);p=u[:,e0>0]@u[:,e0>0].conj().T
 aa=np.vstack([ss.conj().T[fp],I[gm]]);rr=np.concatenate([np.vstack([np.eye(nf)[fp],ss[gm]]),aa],axis=1)
 zz=rr@block_diag(p,I-Pc)@rr.conj().T
 return -(I-Pc)@aa.conj().T@np.linalg.solve(zz,aa@Pc)
c,Uc=eigh(C);base0=direct(0.,np.zeros(len(c)))
for e in [.02,.01,.005]:
 total=np.zeros((4,4),complex)
 for i in range(len(c)):
  v=Uc[:,i]*np.sqrt(c[i]);total+=(direct(e,v)+direct(-e,v)-2*base0)/(2*e*e)
 print('all mode directional FD',e,'error',np.linalg.norm(total-agg(Y[2])),'read',[read(total,m) for m in range(4)],flush=True)
# Marked occupied-source phase, fine F=x_0. Keep the reference coarse Pc and root map S fixed.
# Q_m=i[F,Pi] on the fine block. Y_m=+M G R Q_m R^* G N.
Fsite=np.kron(np.diag([x[0] for x in co]),I)
def qmark(p):return block_diag(1j*(Fsite@p-p@Fsite),np.zeros((4,4)))
QM=[qmark(P0),{t:qmark(a) for t,a in P1.items()},{t:qmark(a) for t,a in P2.items()}]
ZM=jm(jm(R,QM),jd(R));YM=jm(jm(jm(jm(M,GG),ZM),GG),NN)
mf=np.array([read(agg(YM[2]),m) for m in range(4)]);ms=np.array([sum(read(a,m) for t,a in YM[2].items() if t.bit_count()<=3) for m in range(4)]);ml=np.array([sum(read(a,m) for t,a in YM[2].items() if t.bit_count()>3) for m in range(4)])
print('marked graph tags',len(YM[1]),len(YM[2]),'tree norm',np.linalg.norm(YM[0]),'quadratic norm',np.linalg.norm(agg(YM[2])),'tree read',[read(YM[0],m) for m in range(4)],flush=True)
print('marked graph full',mf,'short',ms,'long',ml,'time',time.time()-T0,flush=True)
assert np.max(abs(mf-ms-ml))<1e-12
for k in sorted({t.bit_count() for t in YM[2]}):print('marked size',k,'count',sum(t.bit_count()==k for t in YM[2]),'read',[sum(read(a,m) for t,a in YM[2].items() if t.bit_count()==k) for m in range(4)])
def directmark(e,amp,eta=None):
 h=3*GF.copy()
 for x in co:
  u=slice(4*ix[x],4*ix[x]+4)
  for a in range(4):
   y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);c=amp[j[x,a]] if (x,a) in j else 0.
   h[u,v]+=-.5*s*np.exp(1j*e*c)*Ga@(I-G[a]);h[v,u]+=-.5*s*np.exp(-1j*e*c)*Ga@(I+G[a])
 ss=sum(m*np.exp(1j*e*sum(amp[i] for i in indices)) for m,indices in paths)
 e0,u=eigh(h);p=u[:,e0>0]@u[:,e0>0].conj().T
 aa=np.vstack([ss.conj().T[fp],I[gm]]);rr=np.concatenate([np.vstack([np.eye(nf)[fp],ss[gm]]),aa],axis=1)
 if eta is not None:
  Vphase=np.diag(np.exp(1j*eta*np.diag(Fsite)));p=Vphase@p@Vphase.conj().T
 zz=rr@block_diag(p,I-Pc)@rr.conj().T;gg=np.linalg.inv(zz);m=(I-Pc)@aa.conj().T;nn=aa@Pc
 if eta is not None:return -m@gg@nn
 return m@gg@rr@qmark(p)@rr.conj().T@gg@nn
amp0=np.zeros(len(c));mbase=directmark(0.,amp0)
assert np.max(abs(mbase-YM[0]))<1e-12
vv=Uc[:,7]*np.sqrt(c[7])
for eta in [.02,.01,.005]:
 err=np.linalg.norm((directmark(.03,vv,eta)-directmark(.03,vv,-eta))/(2*eta)-directmark(.03,vv))
 print('source phase direct derivative FD',eta,err,flush=True)
for e in [.02,.01,.005]:
 total=np.zeros((4,4),complex)
 for i in range(len(c)):
  v=Uc[:,i]*np.sqrt(c[i]);total+=(directmark(e,v)+directmark(-e,v)-2*mbase)/(2*e*e)
 print('marked all mode directional FD',e,'error',np.linalg.norm(total-agg(YM[2])),'read',[read(total,m) for m in range(4)],flush=True)
# Connected scalar correction, exact donor rectangular determinant derivative.
AF=[R[0][:,:nf],{t:a[:,:nf] for t,a in R[1].items()},{t:a[:,:nf] for t,a in R[2].items()}]
PJ=[P0,P1,P2];EJ=[np.eye(nf)-P0,{t:-a for t,a in P1.items()},{t:-a for t,a in P2.items()}]
OBS=jm(jm(jm(PJ,jd(AF)),GG),AF);DM=jm(jm(EJ,[1j*Fsite,{},{}]),PJ)
BD=jm(OBS,DM);BZ=jm(GG,ZM)
bd0=np.trace(BD[0]);bz0=.5*np.trace(BZ[0])
bdet1={t:np.trace(a) for t,a in BD[1].items()};babs1={t:.5*np.trace(a) for t,a in BZ[1].items()}
a1={t:.5*np.trace(g0@a) for t,a in Z[1].items()}
print('scalar mark modulus vs det real residual',abs(bd0.real-bz0.real),max(abs(bdet1.get(t,0).real-babs1.get(t,0).real) for t in set(bdet1)|set(babs1)),'a1 max',max(abs(v) for v in a1.values()),'b1 max',max(abs(v) for v in babs1.values()),'det b1 max',max(abs(v) for v in bdet1.values()),flush=True)
SC={}
for (i,t),a in a1.items():
 for (k,u),v in YM[1].items():
  if abs(C[i,k])>1e-14:add(SC,t|u,C[i,k]*a*v)
for (i,t),a in babs1.items():
 for (k,u),v in Y[1].items():
  if abs(C[i,k])>1e-14:add(SC,t|u,C[i,k]*a*v)
W2={t:a.copy() for t,a in YM[2].items()}
for t,a in SC.items():add(W2,t,a)
cf=np.array([read(agg(SC),m) for m in range(4)])
wf=np.array([read(agg(W2),m) for m in range(4)]);ws=np.array([sum(read(a,m) for t,a in W2.items() if t.bit_count()<=3) for m in range(4)])
print('scalar covariance correction',cf,'norm',np.linalg.norm(agg(SC)),'connected marked full',wf,'short',ws,'long',wf-ws,flush=True)
# Exact tagged W4 and its marked derivative in one charged spin block.
# Alpha maps occupied+→empty− graph to two-form e_p^dagger wedge h_h^dagger.
# Four-form coefficient Alpha(A) wedge Alpha(B) in ordered e1,e2,h1,h2 = -epsilon_pq epsilon_hk A_ph B_qk.
eps=np.array([[0,1],[-1,0]])
def cross(a,b):return -np.einsum('pq,hk,ph,qk->',eps,eps,a[:2,2:],b[:2,2:])
w4={};wm4={}
for (i,t),a in Y[1].items():
 for (k,u),b in Y[1].items():
  if abs(C[i,k])>1e-14:w4[t|u]=w4.get(t|u,0)+.5*C[i,k]*cross(a,b)
 for (k,u),b in YM[1].items():
  if abs(C[i,k])>1e-14:wm4[t|u]=wm4.get(t|u,0)+C[i,k]*cross(a,b)
print('single charged W4 full short long',sum(w4.values()),sum(v for t,v in w4.items() if t.bit_count()<=3),sum(v for t,v in w4.items() if t.bit_count()>3),flush=True)
print('single charged W4 marked derivative full short long',sum(wm4.values()),sum(v for t,v in wm4.items() if t.bit_count()<=3),sum(v for t,v in wm4.items() if t.bit_count()>3),flush=True)
# Controlled effective pair annihilator: B=adjoint of tree source graph with the i removed.
# This is not a literal coarse F_c (there is one coarse site).
Bann=(YM[0][:2,2:]/1j).conj().T
W4s={};W4c={}
for (i,t),a in Y[1].items():
 aa=a[:2,2:]
 for (k,u),b in Y[1].items():
  bb=b[:2,2:]
  if abs(C[i,k])>1e-14:
   add(W4s,t|u,C[i,k]*(np.trace(Bann@aa)*bb-aa@Bann@bb))
   # full charged conjugate pair ± and neutral, color trace cancels per common tag.
   add(W4c,t|u,-C[i,k]*(aa@Bann@bb))
def rd2(a,m=0):return -np.trace(G[m][:2,2:].conj().T@a)/2
for name,D in [('single charged trace+exchange',W4s),('color-trace-cancelled charged exchange',W4c)]:
 vv=sum(rd2(a) for a in D.values());ss=sum(rd2(a) for t,a in D.items() if t.bit_count()<=3)
 print('tagged W4 annihilator',name,'full',vv,'short',ss,'long',vv-ss,flush=True)
# Direct scalar-normalized source and connected four-slot derivative; same all-mode covariance via directional FD.
def exact_weighted(e,amp):
 h=3*GF.copy()
 for x in co:
  u=slice(4*ix[x],4*ix[x]+4)
  for a in range(4):
   y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);cc=amp[j[x,a]] if (x,a) in j else 0.
   h[u,v]+=-.5*s*np.exp(1j*e*cc)*Ga@(I-G[a]);h[v,u]+=-.5*s*np.exp(-1j*e*cc)*Ga@(I+G[a])
 ss=sum(m*np.exp(1j*e*sum(amp[i] for i in ids)) for m,ids in paths)
 ee,u=eigh(h);p=u[:,ee>0]@u[:,ee>0].conj().T;aa=np.vstack([ss.conj().T[fp],I[gm]]);rr=np.concatenate([np.vstack([np.eye(nf)[fp],ss[gm]]),aa],axis=1)
 zz=rr@block_diag(p,I-Pc)@rr.conj().T;gg=np.linalg.inv(zz);m=(I-Pc)@aa.conj().T;nn=aa@Pc;zm=rr@qmark(p)@rr.conj().T
 y=-m@gg@nn;ym=m@gg@zm@gg@nn;A=np.exp(.5*(np.linalg.slogdet(zz)[1]-np.linalg.slogdet(Z[0])[1]));bb=.5*np.trace(gg@zm)
 # tuple of unnormalized moments: scalar, graph, scalar mark, graph mark incl scalar, four-form, its mark.
 cc4=.5*cross(y,y);cm4=cross(y,ym)
 return [A,A*y,A*bb,A*(ym+bb*y),A*cc4,A*(cm4+bb*cc4)]
baseW=exact_weighted(0.,np.zeros(len(c)))
for e in [.02,.01,.005]:
 out=[np.zeros_like(x,dtype=complex) for x in baseW]
 for i in range(len(c)):
  v=Uc[:,i]*np.sqrt(c[i]);a,b=exact_weighted(e,v),exact_weighted(-e,v)
  for k in range(len(out)):out[k]+=(a[k]+b[k]-2*baseW[k])/(2*e*e)
 A0,N0,B0,DM0,W40,WM40=baseW;A2,N2,B2,DM2,W42,WM42=out
 # Normalized marked two-slot second coefficient (general form).
 NR=DM2/A0-DM0*A2/A0**2-(N2*B0+N0*B2)/A0**2+2*N0*B0*A2/A0**3
 # For zero tree Y, connected W4 derivative subtracts cross of normalized W2 and marked W2.
 U20=N0/A0;U22=N2/A0-N0*A2/A0**2;UM0=DM0/A0-N0*B0/A0**2;UM2=NR
 WMnorm2=WM42/A0-WM40*A2/A0**2-(W42*B0+W40*B2)/A0**2+2*W40*B0*A2/A0**3
 WC2=WMnorm2-cross(U22,UM0)-cross(U20,UM2)
 print('direct normalized connected FD',e,'two-slot error',np.linalg.norm(NR-agg(W2)),'W4 derivative error',abs(WC2-sum(wm4.values())),flush=True)
PY
```
Signed /root/944_ward_scope.
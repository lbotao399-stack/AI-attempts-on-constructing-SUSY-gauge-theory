# Controlled paired charged quasifree determinant phase and Pfaffian connected mark with literal ideal support convolution
27 Dec UTC, /root/944_ward_scope, OpenAI Codex. Research only, no grade. Extends prior np-tagged-ideal-connected-mark-scalar-W4-complete-gaussian-dec27.md; exact donor rectangular determinant blob 99ccc444c8cc938df7160bc6f07061d8c77ef898 (3)–(8). All 49 ideal gauge variables and original explicit root paths on fine 2^4, one coarse spin block, all-axis AP fermions, periodic rooted ideal Gaussian covariance, same artificial active/path vertex support selector ≤3, unchanged. This is paired charged exterior amplitude, not identification with full interacting physical Majorana Pfaffian.

## 1. Replace single-block positive modulus by actual complex occupied-column amplitude
For one charged sector at gauge tX, use the tautological chart U(P)=P U0 [U0† P U0]^−1/2, U0 fixed occupied orthonormal at free reference. Let Vc fixed columns spanning I−Pc; actual rectangular square matrix A=[R_F U(P),R_c Vc] satisfies AA†=Z. Its complex determinant (including phase) is well defined on this chart; no sqrt detZ replacement. Pair charges by A_+(t)=A(t), A_−(t)=A(−t), same spin frame; count neutral fixed factor only as canceled normalization. Combined A_pair=diag(A_+,A_−). The paired exterior amplitude is det(A_pair)/det(A_pair,0), and equals signed Pf([[0,A_pair],[-A_pair^T,0]])/det(A_pair,0), sign (-1)^{n(n−1)/2}. This Pfaffian is a direct finite skew-matrix representation of the actual controlled paired occupied-column exterior amplitude. It is not a proof that a physical lattice Majorana integration weight in the full gauge ensemble equals this constructed pair amplitude.

Horizontal source mark is U_η'=i(1−P)FU with F=x0, so use A_η'=[R_F i(1−P)FU,0] exactly. b=Tr(A^-1 A_η')=Tr(P R_F† G R_F i(1−P)FP), the prior donor determinant scalar, complex without discarding phase. a1=Tr(A0^-1 A1); first gauge derivative U1=P1 U0, as U0†P1U0=0. Both a1 and b1 cancel identically per union tag in paired sum under t→−t; no imaginary-part deletion. Single-block max a1 =9.59e−17 and b1=3.69e−17 here, tree b0=−1.70e−17−2.67e−16i. At e=.017 and one actual covariance eigenvector direct complex pair determinant =1.0000005562166425−2.25e−16i vs pivot-skew Pf=1.000000556216646+7.88e−16i. Tree determinant/Pf agree ~1e−15. Independent exact phase path exp(iηF) U exp(−iη U†FU) has the correct horizontal derivative; direct signed Pf centered FD errors 7.36e−14, 5.60e−14, 4.26e−13 at η=.02,.01,.005 (absolute roundoff consistent with near-zero derivative). This example does not test a large nonzero phase coefficient; the analytic trace identity is general on the chart.

## 2. Full 36 four-slot coefficients on paired graph
Use C_j=diag(Y_j,(-1)^jY_j) and M_j=diag(Y_{m,j},(-1)^jY_{m,j}). Four particle and four hole slots. Define α(C)=Σ C_ph e_p∧h_h; ordered 4-form coordinates indexed by p<q,h<k. Q(A,B)=α(A)α(B) has coefficient −(A_ph B_qk+B_ph A_qk−A_pk B_qh−B_pk A_qh). In normalized log of source polynomial, degree2 W4=½E Q(C1,C1), marked W4'=E Q(C1,M1); scalar terms and graph squared disconnected pieces cancel. All 36 coordinates preserve union tags, no color cross-term dropped. Independent full graph Pf minors on each selected unexpanded gauge state verify ½Q(Y,Y) exactly to ≤1.1e−25. 1751 tags. W4 norm full .2658191538779458, short .08069170438840897, long .1924948633706438. Marked W4 norm full 1.2748179001718674e−16, short .0004277951480822569, long .00042779514808225286; short/long cancel vectorially, not termwise.

Direct complete all-49 gauge eigenmode centered FD of complex pair weight, graph and graph Pf minors, then normalized connected subtraction, at ε=.02,.01,.005:
two-slot error 1.4784084882e−5,3.6961796073e−6,9.2418569752e−7;
W4 error 3.5877655954e−5,8.9701123143e−6,2.2425717292e−6;
marked W4 error 3.4595516440e−8,8.6496034258e−9,2.1624501004e−9.
All expected O(ε²). The actual direct finite complex aggregate uses determinant identity and direct Pf minors, not prior single-block modulus.

## 3. Explicit paired source-response convolution
Use controlled effective pair annihilator B=diag(adjoint(Ym0/i),adjoint(Ym0/i)); one coarse point has no genuine nonconstant coarse profile F_c, so B is a fixed effective source response, not native coarse phase. For any symmetric covariance pair the exact exterior contraction of W4 into 2-form is Tr(B C1) C1−C1 B C1; for W4' its derivative is Tr(B C1)M1+Tr(B M1)C1−C1 B M1−M1 B C1. Direct ordered exterior interior contractions iota_h iota_e on each of the 36 coefficients exactly agree per each of 1751 union tags to 1.933e−18 (W4), 1.004e−20 (marked W4'). Norms:
W4 contracted full .023235261528003266, short .009729945295660973, long .015899672630187447.
Marked W4' contracted full 2.7299900614565636e−17, short 5.004456281462177e−5, long 5.004456281462186e−5.
Again scalar and full cancellation leave nonzero support-conditioned terms. This gives a signed controlled finite paired convolution, not native stationary coefficient. Native support/guard genealogies require actual donor generator and phase/routing, and no inferred κ, no grade.

## Complete reproducible inline script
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
c,Uc=eigh(C)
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

# Orthonormal occupied columns in local tautological chart U(P)=P U0 (U0* P U0)^(-1/2).
Uf0=U[:,ev>0];Vc0=np.eye(ng)[:,:2] # I-Pc is negative chirality
assert np.linalg.norm(Vc0@Vc0.conj().T-(I-Pc))<1e-10
AA0=np.column_stack([R[0][:,:nf]@Uf0,R[0][:,nf:]@Vc0]);Ai=np.linalg.inv(AA0)
A1={}
for key in set(R[1])|set(P1):
 rp=R[1].get(key,np.zeros_like(R[0]));p=P1.get(key,np.zeros_like(P0))
 # U0*P1 U0=0, so U1=P1 U0.
 au=np.column_stack([rp[:,:nf]@Uf0+R[0][:,:nf]@p@Uf0,rp[:,nf:]@Vc0])
 A1[key]=np.trace(Ai@au)
# Off-diagonal horizontal occupied source scalar, no phase surrogate.
AF=[R[0][:,:nf],{t:a[:,:nf] for t,a in R[1].items()},{}]
PJ=[P0,P1,{}];EJ=[np.eye(nf)-P0,{t:-a for t,a in P1.items()},{}]
# avoid jm grade2 overhead for scalar first order
def jm1(A,B):
 c0=A[0]@B[0];c1={}
 for k,a in A[1].items():add(c1,k,a@B[0])
 for k,b in B[1].items():add(c1,k,A[0]@b)
 return [c0,c1,{}]
OBS=jm1(jm1(jm1(PJ,jd(AF)),GG),AF);DM=jm1(jm1(EJ,[1j*Fsite,{},{}]),PJ)
BD=jm1(OBS,DM);b0=np.trace(BD[0]);b1={t:np.trace(a) for t,a in BD[1].items()}
print('complex horizontal scalar b0',b0,'det a1 max',max(map(abs,A1.values())),'bdet1 max',max(map(abs,b1.values())),flush=True)
# + and - charged columns evaluated at t and -t in SAME spin frame, exact prescribed local chart.
# Neutral block fixed; cancels normalized amplitude. Combined charge-pair scalar det(A+)det(A-).
def pair(a,grade):return block_diag(a[:2,2:],(-1)**grade*a[:2,2:])
Pj=[pair(Y[0],0),{t:pair(a,1) for t,a in Y[1].items()},{t:pair(a,2) for t,a in Y[2].items()}]
Mj=[pair(YM[0],0),{t:pair(a,1) for t,a in YM[1].items()},{t:pair(a,2) for t,a in YM[2].items()}]
# Both scalar first derivatives cancel exactly by charge sign. b_total0=2b0, cancels disconnected normalization.
P1ids=list(it.combinations(range(4),2));H1ids=P1ids
def crosspair(a,b):
 # ordered e_i,e_j,h_k,h_l, exterior α(A)α(B)
 return np.array([-(a[i,k]*b[j,l]+b[i,k]*a[j,l]-a[i,l]*b[j,k]-b[i,l]*a[j,k]) for i,j in P1ids for k,l in H1ids])
PW4={};PM4={}
for (i,t),a in Pj[1].items():
 for (k,u),b in Pj[1].items():
  if abs(C[i,k])>1e-14:
   add(PW4,t|u,.5*C[i,k]*crosspair(a,b))
 for (k,u),b in Mj[1].items():
  if abs(C[i,k])>1e-14:add(PM4,t|u,C[i,k]*crosspair(a,b))
print('paired W4',len(PW4), 'norm full/short/long',*[np.linalg.norm(z) for z in [agg(PW4),sum(a for t,a in PW4.items() if t.bit_count()<=3),sum(a for t,a in PW4.items() if t.bit_count()>3)]],flush=True)
print('paired marked W4',len(PM4), 'norm full/short/long',*[np.linalg.norm(z) for z in [agg(PM4),sum(a for t,a in PM4.items() if t.bit_count()<=3),sum(a for t,a in PM4.items() if t.bit_count()>3)]],flush=True)
# Determinant/Pfaffian identity with pivoted generic antisymmetric elimination, no determinant used inside pf.
def pf(a):
 a=a.copy();r=1.+0j;n=len(a)
 for k in range(0,n,2):
  j=k+1+np.argmax(abs(a[k,k+1:]))
  if abs(a[k,j])<1e-14:return 0j
  if j!=k+1:a[[j,k+1],:]=a[[k+1,j],:];a[:,[j,k+1]]=a[:,[k+1,j]];r=-r
  v=a[k,k+1];r*=v
  if k+2<n:
   u=a[k,k+2:].copy();w=a[k+1,k+2:].copy()
   a[k+2:,k+2:]-=(np.outer(u,w)-np.outer(w,u))/v
 return r
def pfdet(A):
 n=len(A);z=np.zeros_like(A)
 return (-1)**(n*(n-1)//2)*pf(np.block([[z,A],[-A.T,z]]))
def graph_pf4(a):
 return np.array([pf(np.block([[np.zeros((2,2)),a[np.ix_([i,j],[k,l])]],[-a[np.ix_([i,j],[k,l])].T,np.zeros((2,2))]])) for i,j in P1ids for k,l in H1ids])
def exact_one(e,amp):
 h=3*GF.copy()
 for x in co:
  u=slice(4*ix[x],4*ix[x]+4)
  for a in range(4):
   y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);cc=amp[j[x,a]] if (x,a) in j else 0.
   h[u,v]+=-.5*s*np.exp(1j*e*cc)*Ga@(I-G[a]);h[v,u]+=-.5*s*np.exp(-1j*e*cc)*Ga@(I+G[a])
 ss=sum(m*np.exp(1j*e*sum(amp[i] for i in ids)) for m,ids in paths)
 ee,u=eigh(h);p=u[:,ee>0]@u[:,ee>0].conj().T;aa=np.vstack([ss.conj().T[fp],I[gm]]);rr=np.concatenate([np.vstack([np.eye(nf)[fp],ss[gm]]),aa],axis=1)
 zz=rr@block_diag(p,I-Pc)@rr.conj().T;gg=np.linalg.inv(zz);m=(I-Pc)@aa.conj().T;nn=aa@Pc;zm=rr@qmark(p)@rr.conj().T
 v,w=eigh(Uf0.conj().T@p@Uf0);u0=p@Uf0@((w*v**(-.5))@w.conj().T)
 Ac=np.column_stack([rr[:,:nf]@u0,rr[:,nf:]@Vc0]);dUc=1j*(np.eye(nf)-p)@Fsite@u0;dAc=np.column_stack([rr[:,:nf]@dUc,np.zeros((len(Ac),2))])
 # Full complex horizontal derivative of native determinant section.
 b=np.trace(np.linalg.solve(Ac,dAc));y=-m@gg@nn;ym=m@gg@zm@gg@nn
 return Ac,b,y[:2,2:],ym[:2,2:],rr,u0,p
det0=np.linalg.det(AA0)**2
def exact_pair(e,amp,checkpf=False,eta=None):
 a,b,y,ym,_,_,_=exact_one(e,amp);c,d,z,zm,_,_,_=exact_one(-e,amp)
 A=block_diag(a,c);ampv=np.linalg.det(A)/det0;bb=b+d;y=block_diag(y,z);ym=block_diag(ym,zm)
 if checkpf:
  pp=pfdet(A)/det0
  assert abs(pp-ampv)<1e-9
  assert np.max(abs(graph_pf4(y)-.5*crosspair(y,y)))<1e-12
  print('paired exact PF scalar',pp,'det',ampv,'b',bb,'graph pf residual',np.max(abs(graph_pf4(y)-.5*crosspair(y,y))),flush=True)
 q4=graph_pf4(y);qm4=crosspair(y,ym)
 return [ampv,ampv*y,ampv*bb,ampv*(ym+bb*y),ampv*q4,ampv*(qm4+bb*q4)]
baseW=exact_pair(0.,np.zeros(len(c)),True)
exact_pair(.017,Uc[:,7]*np.sqrt(c[7]),True)
for e in [.02,.01,.005]:
 out=[np.zeros_like(x,dtype=complex) for x in baseW]
 # ±e pair identical up to swapping charge slots; must retain charge-specific graph components.
 for i in range(len(c)):
  v=Uc[:,i]*np.sqrt(c[i]);a,b=exact_pair(e,v),exact_pair(-e,v)
  for k in range(len(out)):out[k]+=(a[k]+b[k]-2*baseW[k])/(2*e*e)
 A0,N0,B0,DM0,W40,WM40=baseW;A2,N2,B2,DM2,W42,WM42=out
 U20=N0/A0;U22=N2/A0-N0*A2/A0**2;UM0=DM0/A0-N0*B0/A0**2
 NR=DM2/A0-DM0*A2/A0**2-(N2*B0+N0*B2)/A0**2+2*N0*B0*A2/A0**3
 W4norm2=W42/A0-W40*A2/A0**2-crosspair(U20,U22)
 WMnorm2=WM42/A0-WM40*A2/A0**2-(W42*B0+W40*B2)/A0**2+2*W40*B0*A2/A0**3
 WC2=WMnorm2-crosspair(U22,UM0)-crosspair(U20,NR)
 print('direct paired complex determinant connected FD',e,'two-slot err',np.linalg.norm(NR-agg(Mj[2])),'W4 err',np.linalg.norm(W4norm2-agg(PW4)),'marked W4 err',np.linalg.norm(WC2-agg(PM4)),flush=True)

# Exact independent determinant phase derivative, use horizontal path at eta=0.
# U_eta=exp(i eta F) U exp(-i eta U* F U), so U* U_eta'=0.
def exact_pair_phase(e,amp,eta):
 A=[]
 for es in [e,-e]:
  ac,b,y,ym,rr,u0,p=exact_one(es,amp)
  w,v=eigh(u0.conj().T@Fsite@u0)
  ui=np.exp(1j*eta*np.diag(Fsite))[:,None]*u0@((v*np.exp(-1j*eta*w))@v.conj().T)
  A.append(np.column_stack([rr[:,:nf]@ui,rr[:,nf:]@Vc0]))
 return pfdet(block_diag(*A))/det0
vv=Uc[:,7]*np.sqrt(c[7]);ee=.017
a,b,y,ym,_,_,_=exact_one(ee,vv);aa,bb,z,zz,_,_,_=exact_one(-ee,vv)
A=np.linalg.det(block_diag(a,aa))/det0;bp=b+bb
for eta in [.02,.01,.005]:
 f=(exact_pair_phase(ee,vv,eta)-exact_pair_phase(ee,vv,-eta))/(2*eta)
 print('exact PF horizontal source scalar derivative FD',eta,'error',abs(f-A*bp),flush=True)
# Genuine complementary 4-slot coordinates and effective paired source annihilation,
# with full trace and exchange automatically present.
Bann=block_diag((YM[0][:2,2:]/1j).conj().T,(YM[0][:2,2:]/1j).conj().T)
def iota(form,p):
 out={}
 for ids,a in form.items():
  if p in ids:
   k=ids.index(p);key=ids[:k]+ids[k+1:];out[key]=out.get(key,0)+(-1)**k*a
 return out
def contract4(x,B):
 form={(i,j,k+4,l+4):v for (i,j),(k,l),v in zip(it.chain.from_iterable([[(i,j)]*6 for i,j in P1ids]),H1ids*6,x)};out={}
 for p in range(4):
  for h in range(4):
   for ids,v in iota(iota(form,p),h+4).items():out[ids]=out.get(ids,0)+B[h,p]*v
 return np.array([[out.get((p,h+4),0) for h in range(4)] for p in range(4)])
# independent bilinear contraction formula C(C') etc.
d24={};dm24={}
for (i,t),a in Pj[1].items():
 for (k,u),b in Pj[1].items():
  if abs(C[i,k])>1e-14:add(d24,t|u,C[i,k]*(np.trace(Bann@a)*b-a@Bann@b))
 for (k,u),b in Mj[1].items():
  if abs(C[i,k])>1e-14:add(dm24,t|u,C[i,k]*(np.trace(Bann@a)*b+np.trace(Bann@b)*a-a@Bann@b-b@Bann@a))
for name,W,D in [('W4',PW4,d24),('marked W4',PM4,dm24)]:
 err=max(np.linalg.norm(contract4(v,Bann)-D.get(t,0)) for t,v in W.items())
 ff=agg(D);ss=sum(a for t,a in D.items() if t.bit_count()<=3)
 print('paired support convolution',name,'max per tag exterior-vs-B formula error',err,'norms full/short/long',np.linalg.norm(ff),np.linalg.norm(ss),np.linalg.norm(ff-ss),flush=True)
 assert err<1e-12
PY

```

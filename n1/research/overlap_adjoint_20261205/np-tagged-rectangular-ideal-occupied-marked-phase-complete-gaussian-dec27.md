# Occupied-source marked graph with complete controlled Gaussian covariance and signed support selector
27 December UTC. /root/944_ward_scope, OpenAI Codex. Research only, no score or repository write. Extends exact preceding controlled N2^4 full49 Gaussian unmarked graph `np-tagged-rectangular-ideal-complete-gaussian-signed-cancellation-dec27.md`. This is an explicit **marked graph tangent**, not full physical marked axial source (normalizer/W4/contact/actual donor path genealogy not supplied). Exact inline executable below.

Fine AP2^4, coarse one spin block, periodic linear gauge with rooted15 tree/live49 and positive H=d1^T d1+Q^TQ. All49 covariance coordinates included in exact grade2 contraction. Same fixed ideal active-Wilson-link and differentiated root-path vertex tags; constant free matrices fixed background; literal ideal short selector at most3 tagged vertices. Not native connected-ball cover.

## Source derivative
At fine sites define F=x0 (real site multiplication; fixed profile, no claim global uniform continuum gradient). Change the actual fine occupied subspace by Π(ε,η)=exp(iηF) Π(ε) exp(−iηF), holding root map S and coarse reference Pc fixed. Exact derivative at η=0 is i[F,Π]. It is the controlled analog of the occupied-phase generator used in the literal axial graph theorem; no scalar phase of filled determinant line included. For Q=diag(Π,I−Pc), R,M,N as rectangular graph, Z=RQR†, inverse G, Y=−MGN, the exact source derivative is
    Q_m=diag(i[F,Π],0), Z_m=R Q_m R†,
    Y_m=+ M G Z_m G N .
Every product uses the same covariance-contracted jet algebra: coefficient order2 E[A2]B0 + A0E[B2]+Σ C_ij A1_i B1_j, literal support union before grouping. Q_m inherits Pi derivative tags. F is a fixed test multiplication and not part of the active-variable vertex selector. Gamma=diag(−,−,+,+), occupied Pc=P+ to empty P−, read explicitly −Tr(γ_{−,+}†Y_{−,+})/2. Factor i from source phase retained in reported numbers; divide by i if selecting real phase-normalized diagnostic. No native physical axial normalization inferred.

## Executed outputs
Marked graph tag counts 148 at grade1, 1751 at covariance-contracted grade2. Tree norm .214094706618; grade2 full matrix norm .001426369878. Tree projection axis0 −0.151387818866 i, transverse ~0. Signed grade2 projection:
* full axis0 +0.00100859581 i, transverse ≲3e−16
* ideal short ≤3: +0.154021097244 i axis0, +0.005549119507 i in each other axis
* ideal long: −0.1530125014 i axis0, −0.005549119507 i transverse.
The last equals full minus short within 1e−12. Axis0 full, short, long divided by the common tree read are respectively −0.00666233, −1.01739426, +1.01073192. Large signed cancellations persist even after complete Gaussian averaging for a genuine oriented marked graph, not only the unmarked graph whose full quadratic coefficient vanished. The transverse support parts cancel only in full sum. No claim actual physical marked rotation violation: ideal selector is an artificial active/support vertex cut, not native.

Independent controls: direct unexpanded rectangular graph under finite η-phase, fixed nonzero ε=.03 and covariance eigenmode7, centered derivative errors η=.02,.01,.005 are 1.42727e−5,3.56822e−6,8.92058e−7 (O(η²)). Direct exact marked derivative from unexpanded H,S at ±ε along each of all49 sqrt-covariance eigenmode directions gives full covariance quadratic coefficient errors eps=.02,.01,.005: 1.039165e−5,2.598006e−6,6.495945e−7, ratio≈4. Axis0 read tends +0.00100859581 i and residual transverse decays. This tests full graph including source variation and actual covariance, not native record tags or other physical terms.

## Scope
Same ideal Gaussian defined from periodic plaquette Hessian and harmonic penalty, all49 modes. Exact signed support partition demonstrates quantitatively that an oriented normalized-source graph can have a small full coefficient as difference of large short/long pieces. Neither complete physical phase transfer defect Δmap nor W4/source cumulants nor native donor connected-cover/masks are supplied. This computation cannot determine e_a or a nonperturbative coefficient, but validates the support-sensitive graph machinery including an explicit marked source derivative and gives a controlled counterexample to inferring support-part cancellation from small full value.

Exact executable ran inline in read-only shell. 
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
PY
```

Signed /root/944_ward_scope.
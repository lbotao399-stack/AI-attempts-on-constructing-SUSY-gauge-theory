# Controlled full 49-mode Gaussian tagged rectangular graph: full cancellation, nonzero short and long
27 December UTC. /root/944_ward_scope, OpenAI Codex. Research only; no grade or repository write. Exact executable below. Extends selected model `np-tagged-rectangular-ideal-selected-gaussian-contraction-dec27.md`. Same small 2^4 AP spin block, periodic gauge, rooted15 tree/live49 and positive ideal Gaussian H=d1^T d1+Q^TQ, min gap .01693620818. This time ALL 49 real gauge coordinates of this defined controlled Gaussian are included in the graph's quadratic coefficient, no selected-mode truncation. Not full nonperturbative donor gauge measure, not full marked current/source or native connected-cover selector.

Efficient exact quadratic Gaussian jet algebra: constant matrices fixed background, first degree indexed by (actual Gaussian link index, active/path vertex support), second degree indexed by support already contracted over all 49 covariance indices. Product E[(AB)_2]=E[A2]B0+A0E[B2]+Σ_ij Cij A1_i B1_j; supports union before grouping equal vertex tags. For inverse G2 use corresponding exact formula with both Z1 factors. H1_i literal oriented Wilson link derivative, H2 averaged diagonal term; P2 evaluated via exact spectral divided differences and all Cij, grouping in eigenbasis before final matrix transform. Explicit root paths 384; S1 emits every live edge on its ordered path, S2 uses exact negative half path variance. Ideal short predicate ≤3 vertices, not native donor connected cover/guard. Vertices of fixed free kernels untagged background, same controlled convention as previous note. Threshold |Cij|≤1e−14 skipped in contraction as floating structural-zero tolerance; independent all-mode directional full graph test below checks the result.

Executed: expected occupied projector Taylor identity residual 4.996e−16; P degree1 tags49, contracted grade2 tags408; Z degree1/2 148/1751, Y likewise. Runtime ≈8.5s for tagged coefficient. Complete Gaussian Y2 matrix norm 5.95e−16 (full cancels numerically). Signed axial read in occupied Γ+→empty Γ− frame:
* full ~0 (all components ≲3e−16)
* literal short≤3 vertices (−1.448395e−5,+1.448395e−5,−1.448395e−5,+1.448395e−5)
* long exactly opposite (+1.448395e−5,−1.448395e−5,+1.448395e−5,−1.448395e−5).
Support-size tag counts 2:32, 3:79, 4:318, 5:220, 6:476, 7:470, 8:156. Short nonzero comes from size3. Long size4,5,6,7 cancel partly, leaving precise opposite; size8 ≈numerical zero. Full graph cancellation therefore does NOT imply short or long vanishing under an explicit support tag partition, even with complete controlled Gaussian covariance. This is more informative than earlier selected two-link marginal.

Independent direct check diagonalizes full C and sums unexpanded exact H,S,Y centered second differences along all 49 sqrt-eigenvalue directions. This probes the full Gaussian quadratic coefficient without record decomposition. At eps=.02,.01,.005 matrix errors vs complete tagged sum 5.84554e−8,1.45837e−8,3.55493e−9, expected O(eps²); full direct projected reads tend zero. This check does not numerically validate individual short tags (those follow the declared exact union algebra), nor test complete Gaussian higher orders. Read-only cloud, exact inline script retained.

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
PY
```

Signed /root/944_ward_scope.
# Executable tagged rectangular projector jet: controlled ideal block
27 December UTC. /root/944_ward_scope, OpenAI Codex. Research only, no score/repository write. This is the ideal kinematic rectangular graph contribution, not full marked grade2 gauge average or native stationary placement. Source convention from prior ideal 945/npcoef rectangular code and `np-native-axial-grade2-record-generator-path-precursor-dec27.md`.

**Setup and exact selector.** Fine 2^4 all-axis AP, one charged Cartan spin block (64 slots), one coarse four-spin block. Hermitian Wilson kernel Γ(W+iγsin) with W=3−Σcos. Actual two local variation links ((0,0,0,0),axis0, amplitude1) and ((0,1,1,0),axis3, amplitude.7. Gauge orientations U=e^{iεc}. Coarse frame from S0 compressed centered B=D^-1−1. S is one-box uniform root-to-site path average over all 24 coordinate orders, 384 path records. This differs from donor's full four-box fixed-L stationary kernel; it is a deliberately small controlled ideal test. A record support tag contains *actual differentiated Wilson link endpoints and active IDs* or full explicit differentiated root-path vertex support and active IDs. Constant/free matrices have empty support tag: they are fixed ideal background, not claimed to regenerate their original native dependency sets. Products take bitwise union of literal tags; group only identical active IDs and vertex support. Ideal short predicate: at most 3 tagged vertices on this finite block. This is not the connected-ball native cover, no donor mask/guard classification or replica history.

For the gapped Wilson projection, exact first and second coefficient matrices use divided differences of f=1_{E>0}, repeated nodes with f'=0. All H1,H2 contributions are emitted per link tag, and P2 ordered H1_i H1_j terms are tagged by union. Rectangular graph uses R,Q,M,N and Z=RQR†, G=Z^-1, Y=−MGN. Jet products convolve weak grade and union tags, inverse G1=−G0 Z1 G0, G2=G0 Z1 G0 Z1 G0−G0 Z2 G0. S2 is the ε² coefficient of commuting Cartan path phase, not its second derivative, independently checked by finite difference of literal full fine H and root paths. Noncommuting color-path order was separately checked in the path precursor. Because Γ=diag(−,−,+,+), Pc=P+, the nonzero map is occupied plus to empty minus. Read is explicitly −Tr(γ_{−,+}† Y_{−,+})/2 in this control frame, not a physical normalization claim.

**Executed results:** projection first/second algebra residuals 4.1633e−17,1.6671e−17; H gap 3.60555, Z gap .71021585; S tag counts [1,20,20], Y [1,21,124], ||Y0|| 3.46e−16, ||Y1|| .09223992, ||Y2|| .0001784423. Direct recomputation of arbitrary small finite ε gives quadratic coefficient errors (ε=.02,.01,.005) 1.7030e−8,4.2578e−9,1.0653e−9 and first coefficient errors 6.1596e−6,1.5399e−6,3.8498e−7. Both have expected O(ε²) scale. Full signed axial Y2 reads (~0,−8.92211319e−5,+8.92211319e−5,~0); short≤3 vertices all ≲1.3e−17; long exactly full minus short within 1e−13. For axis1 the signed size5,6,7 contributions −8.11101199e−6,−4.63486399e−5,−3.47614799e−5 sum to full. Tag support sizes 2,3,4,5,6,7,8 have record counts 2,3,12,26,36,33,12. No selector inference from FFT.

Pure gauge control: θ=.13x0−.27x1+.41x2+.09x3, root0. Direct all-link phase derivative H1=i[θ,H0] residual 0, spectral P1=i[θ,P0] residual 4.3673e−16, literal S1=−iS0θ residual 9.7145e−17; direct finite gauge transform of full rectangular graph unchanged 4.0820e−17. This verifies orientation and root/gauge/spin derivative through full ideal graph. It does not make the ideal partial tag selector gauge covariant under arbitrary regrouping, nor justify a nonzero physical anomaly coefficient.

**Scope:** explicit executable signed full-minus-short result for controlled ideal differentiated-path/link support, showing such record-sensitive a quadratic read can survive while short read vanishes. It does not include full actual donor grouped kernel support, root guard/mask history, transfer through fixed actual unmarked RG steps, conditional Gaussian covariance averaging, W4 or marked current source phase. Those are the remaining suppliers for native e_a. Full source/grade2 graph extension must preserve actual test/guard records and cannot substitute our active-vertex selector. Environment was read-only, so ran inline and preserved exact executable below rather than claim a file was written. No score.

## Exact executable (run as bash)
```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python - <<'PY'
import numpy as np,itertools as it
from scipy.linalg import eigh,block_diag
N=2;V=16;nf=64;ng=4
co=list(it.product(range(2),repeat=4)); ix={x:i for i,x in enumerate(co)}
I2=np.eye(2);z=np.zeros((2,2));pa=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
G=np.array([np.block([[z,1j*s],[-1j*s,z]]) for s in pa]+[np.block([[z,I2],[I2,z]])]);Ga=G[0]@G[1]@G[2]@G[3];I=np.eye(4)
pp=(I+Ga)/2;pm=(I-Ga)/2;fp=np.where(np.tile(np.diag(pp).real,V)>.5)[0];gm=np.where(np.diag(pm).real>.5)[0];GF=np.kron(np.eye(V),Ga);PM=np.kron(np.eye(V),pm)
act={((0,0,0,0),0):(0,1.),((0,1,1,0),3):(1,.7)}
def nb(x,a):
 y=list(x);y[a]=(y[a]+1)%2;return tuple(y),(-1 if x[a]==1 else 1)
def add(D,t,M):
 if t in D:D[t]+=M
 else:D[t]=M.copy()
def agg(D):return sum(D.values(),start=np.zeros_like(next(iter(D.values()))))
def jd(A):return [{k:a.conj().T for k,a in d.items()} for d in A]
def jm(A,B):
 C=[{} for _ in range(3)]
 for n in range(3):
  for i in range(n+1):
   for a,x in A[i].items():
    for b,y in B[n-i].items():add(C[n],a|b,x@y)
 return C
H0=3*GF.copy();H1={};H2={}
for x in co:
 u=slice(4*ix[x],4*ix[x]+4)
 for a in range(4):
  y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);A=-.5*s*Ga@(I-G[a]);B=-.5*s*Ga@(I+G[a])
  H0[u,v]+=A;H0[v,u]+=B
  if (x,a) in act:
   j,c=act[x,a];t=(1<<ix[x])|(1<<ix[y])|(1<<(V+j));h=np.zeros((nf,nf),complex);h[u,v]+=1j*c*A;h[v,u]-=1j*c*B;add(H1,t,h)
   h=np.zeros((nf,nf),complex);h[u,v]-=.5*c*c*A;h[v,u]-=.5*c*c*B;add(H2,t,h)
ev,U=eigh(H0);f=(ev>0).astype(float);P0=U[:,f>0]@U[:,f>0].conj().T;d=ev[:,None]-ev[None,:];F=np.divide(f[:,None]-f[None,:],d,out=np.zeros_like(d),where=abs(d)>1e-9)
D=ev[:,None,None]-ev[None,None,:];F2=np.divide(F[:,:,None]-F[None,:,:],D,out=np.zeros((nf,nf,nf)),where=abs(D)>1e-9)
for i in range(nf):
 for j in np.flatnonzero(abs(ev[i]-ev)<1e-9):F2[i,:,j]=np.divide(-F[i],ev[i]-ev,out=np.zeros(nf),where=abs(ev[i]-ev)>1e-9)
P1={};P2={};HH={}
for t,h in H1.items():
 h=U.conj().T@h@U;HH[t]=h;add(P1,t,U@(F*h)@U.conj().T)
for t,h in H2.items():add(P2,t,U@(F*(U.conj().T@h@U))@U.conj().T)
for t,h in HH.items():
 for u,k in HH.items():add(P2,t|u,U@np.einsum('ikj,ik,kj->ij',F2,h,k,optimize=True)@U.conj().T)
print('projection residuals',np.max(abs(agg(P1)-P0@agg(P1)-agg(P1)@P0)),np.max(abs(agg(P2)-P0@agg(P2)-agg(P2)@P0-agg(P1)@agg(P1))))
assert np.max(abs(agg(P2)-P0@agg(P2)-agg(P2)@P0-agg(P1)@agg(P1)))<1e-10
S=[{},{},{}];paths=[]
for x in co:
 for order in it.permutations(range(4)):
  p=[0]*4;tag=1;c=0.
  for a in order:
   if x[a]:
    if (tuple(p),a) in act:
     j,v=act[tuple(p),a];tag|=1<<(V+j);c+=v
    p[a]+=1;tag|=1<<ix[tuple(p)]
  M=np.zeros((ng,nf),complex);M[:,4*ix[x]:4*ix[x]+4]=I/96;paths.append((M,c))
  add(S[0],0,M)
  if c:add(S[1],tag,1j*c*M);add(S[2],tag,-.5*c*c*M)
s0=agg(S[0]);K=s0@(np.linalg.inv(PM+GF@P0)-np.eye(nf))@s0.conj().T;Pc=Ga@(np.linalg.inv(I+K)-pm)
assert np.max(abs(Pc@Pc-Pc))<1e-9
R=[{},{},{}];M=[{},{},{}];NN=[{},{},{}]
for n in range(3):
 for t,s in S[n].items():
  af=np.vstack([np.eye(nf)[fp] if n==0 else np.zeros((len(fp),nf)),s[gm]])
  a=np.vstack([s.conj().T[fp],I[gm] if n==0 else np.zeros((len(gm),ng))])
  add(R[n],t,np.concatenate([af,a],axis=1));add(M[n],t,(I-Pc)@a.conj().T);add(NN[n],t,a@Pc)
Q=[{0:block_diag(P0,I-Pc)},{t:block_diag(a,np.zeros((4,4))) for t,a in P1.items()},{t:block_diag(a,np.zeros((4,4))) for t,a in P2.items()}]
Z=jm(jm(R,Q),jd(R));g0=np.linalg.inv(agg(Z[0]));GG=[{0:g0},{},{}]
for t,a in Z[1].items():add(GG[1],t,-g0@a@g0)
for t,a in Z[2].items():add(GG[2],t,-g0@a@g0)
for t,a in Z[1].items():
 for u,b in Z[1].items():add(GG[2],t|u,g0@a@g0@b@g0)
Y=[{t:-a for t,a in x.items()} for x in jm(jm(M,GG),NN)]
def direct(e):
 h=3*GF.copy()
 for x in co:
  u=slice(4*ix[x],4*ix[x]+4)
  for a in range(4):
   y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);c=act.get((x,a),(0,0.))[1]
   h[u,v]+=-.5*s*np.exp(1j*e*c)*Ga@(I-G[a]);h[v,u]+=-.5*s*np.exp(-1j*e*c)*Ga@(I+G[a])
 s=sum(m*np.exp(1j*e*c) for m,c in paths);ev,u=eigh(h);p=u[:,ev>0]@u[:,ev>0].conj().T
 a=np.vstack([s.conj().T[fp],I[gm]]);r=np.concatenate([np.vstack([np.eye(nf)[fp],s[gm]]),a],axis=1)
 zz=r@block_diag(p,I-Pc)@r.conj().T
 return -(I-Pc)@a.conj().T@np.linalg.solve(zz,a@Pc)
base=direct(0.)
print('gaps',min(abs(ev)),min(np.linalg.eigvalsh(agg(Z[0]))),'paths',len(paths),'S tags',[len(x) for x in S],'Y tags',[len(x) for x in Y],'Y norms',[np.linalg.norm(agg(x)) for x in Y])
assert np.max(abs(base-agg(Y[0])))<1e-11
for e in [.02,.01,.005]:
 a,b=direct(e),direct(-e);d1=(a-b)/(2*e);d2=(a+b-2*base)/(2*e*e)
 print('FD',e,np.linalg.norm(d1-agg(Y[1])),np.linalg.norm(d2-agg(Y[2])))
def read(a,m):return -np.trace(G[m][:2,2:].conj().T@a[:2,2:])/2
def n(t):return (t&((1<<V)-1)).bit_count()
full=np.array([read(agg(Y[2]),m) for m in range(4)])
short=np.array([sum(read(a,m) for t,a in Y[2].items() if n(t)<=3) for m in range(4)])
long=np.array([sum(read(a,m) for t,a in Y[2].items() if n(t)>3) for m in range(4)])
assert np.max(abs(full-short-long))<1e-13
print('full',full,'short',short,'long',long)
for a in sorted({n(t) for t in Y[2]}):
 print('support size',a,'records',sum(n(t)==a for t in Y[2]),'axial',[sum(read(v,m) for t,v in Y[2].items() if n(t)==a) for m in range(4)])
# Independent exact pure-gauge first derivative check: theta(root)=0, all 64 links.
theta=np.array([.13*x[0]-.27*x[1]+.41*x[2]+.09*x[3] for x in co]);T=np.kron(np.diag(theta),I)
HG=np.zeros((nf,nf),complex)
for x in co:
 u=slice(4*ix[x],4*ix[x]+4)
 for a in range(4):
  y,s=nb(x,a);v=slice(4*ix[y],4*ix[y]+4);c=theta[ix[x]]-theta[ix[y]]
  HG[u,v]+=-.5*s*1j*c*Ga@(I-G[a]);HG[v,u]+=.5*s*1j*c*Ga@(I+G[a])
a=U.conj().T@HG@U;PG=U@(F*a)@U.conj().T
SG=np.zeros_like(s0)
for x in co:
 for order in it.permutations(range(4)):
  h=[0]*4;c=0.
  for m in order:
   if x[m]:
    y=h.copy();y[m]+=1;c+=theta[ix[tuple(h)]]-theta[ix[tuple(y)]];h=y
  SG[:,4*ix[x]:4*ix[x]+4]+=1j*c*I/96
print('Gamma',np.diag(Ga),'pure gauge H/P/S errors',np.max(abs(HG-1j*(T@H0-H0@T))),np.max(abs(PG-1j*(T@P0-P0@T))),np.max(abs(SG+1j*s0@T)))
assert max(np.max(abs(HG-1j*(T@H0-H0@T))),np.max(abs(PG-1j*(T@P0-P0@T))),np.max(abs(SG+1j*s0@T)))<1e-12
# Direct gauge transform of full rectangular graph (root phase =0).
ee=.3;Usite=np.diag(np.repeat(np.exp(1j*ee*theta),4));pg=Usite@P0@Usite.conj().T;ss=s0@Usite.conj().T
af=np.vstack([np.eye(nf)[fp],ss[gm]]);aa=np.vstack([ss.conj().T[fp],I[gm]]);rr=np.concatenate([af,aa],axis=1)
yg=-(I-Pc)@aa.conj().T@np.linalg.solve(rr@block_diag(pg,I-Pc)@rr.conj().T,aa@Pc)
print('full rectangular pure-gauge error',np.linalg.norm(yg-base))
assert np.linalg.norm(yg-base)<1e-12
PY
```

Signed /root/944_ward_scope.
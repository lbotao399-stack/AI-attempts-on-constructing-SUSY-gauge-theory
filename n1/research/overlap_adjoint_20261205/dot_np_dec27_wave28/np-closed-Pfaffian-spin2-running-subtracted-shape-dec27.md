# Explicit running subtraction in finite bare O Gram shape (Dec 27)

Follow-up to np-closed-Pfaffian-spin2-bare-Gram-dec27.md. Bare toron-deleted periodic gauge Gaussian, literal AP massless adjoint overlap fermion Hessian at identity, linear clover, native f++² local O, coefficient of g². No physical MOM or full interacting comparison.

Let A_N(d)=G1/G0 for closed Pf loop. Exact kinetic shift Π→Π+c hatk²P_T changes A_N by +2c for any point or any finite supported O profile; because CΠC changes by cC, the two Wick lines both get factor (1+cg²). Universal fermion polarization -Π11(k_fund)/hatk_fund² = A logN + C + o(1), A=1/(6π²). Explicit running subtraction uses Π_sub=Π+A logN·hatk²P_T. Hence S_N(d)=A_N(d)+2A logN. Comparing a common relative shape N→2N, d→2d, the residual after expected one-loop logarithm is A_{2N}(2d)−A_N(d)+2A log2 = S_{2N}(2d)−S_N(d). This compares bare finite box shape, not diagonal weak coupling or physical continuum matching. Same-N displacement ratios cancel local kinetic term exactly. Finite reference variant Π_ref=Π+r_N^{pol}hatk²P_T with r_N^{pol}=−Π11(k_fund)/hatk_fund² gives A_N+2r_N^{pol}; removes exact finite reference amplitude rather than universal log only, also not physical MOM.

New full orbit computation improves prior code via exact analytic D inverse and indexed AP momentum q values (modulo N). N10 125 orbits, max longitudinal7.21e−14, direct random orbit error4.62e−15; actual all momenta deterministic. N10 d1..5:
v=[−.026295815861884963,.03898912710546333,.008532598361837482,.0026791436282195633,.0016565244318837932]
δv=[−.00027271380670516876,.00046772158546089584,.00011605373002878696,.000027143241905089842,.000012380183934980704]
A_N=[.020741992424768964,.02399241122766027,.027202435906943347,.02026262542940111,.014947179403689212].
N4/6/8 from prior note. Half-period S_N(N/2) at N4,6,8,10=.06881687374992494,.08897520972009926,.09328428445019582,.09271406175680892. Fixed d2 raw A_N N6/8/10=.024134051566886715,.024033970408351615,.02399241122766027. Progress suggests small finite box residual stabilizes when subtract log; no extrapolation or certified convergence estimate.

Independent explicit subtraction using full FFT, N4/8. Define finite supported discrete O profile f averaging O(0) and O(se1), with s=N/4, and partner reflected/translated by d e4. The Gram is arithmetic mean over r−se1,r,r,r+se1 of local quadratic Wick Gram, not square of linearly smeared F. This is two-point o-profile with disjoint support, not smooth continuum shape. Build full modes B0,B1,B_sub and inverse FFT, verify max |B_sub−B1−AlogN B0| N4 4.34e−19, N8 8.67e−19. Relative coefficient shift agrees to ≤2.1e−17. Same physical lattice fractions scaled N4→8:
| N | d | s | N^8 G0 | raw ratio | log-subtracted ratio |
|---|---|---|---|---|---|
|4|1|0|138.24|.0175208062361|.0643411347512|
|4|1|1|75|.0178767717234|.0646971002385|
|4|2|0|2400|.0219965452348|.0688168737499|
|4|2|1|1425.3333333|.0221591169924|.0689794455075|
|8|2|0|154684.424192|.0240339704084|.0942644631810|
|8|2|2|78413.0767015|.0240406647493|.0942711575220|
|8|4|0|2148.24571931|.0230537916775|.0932842844502|
|8|4|2|1240.20433244|.0214005351953|.0916310279679|

Quarter period N4 d1 has severe tree clover artifact; not meaningful continuum comparison. Half period free N^8G0 drifts modestly compared to quarter. Numerics deterministic double precision, no MC uncertainty; direct orbit/gauge identities give rounding consistency, not interval certification. Matched half-period running-subtracted residual improves as N grows. N12 job pending at first save; append actual output later.

## Exact runnable code
N10/12 full orbit:

```python
import numpy as np,itertools,time
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4);G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1]);eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]])
plane=list(itertools.combinations(range(4),2))
def tr(x):return np.trace(x,axis1=-2,axis2=-1)
def free(p):
 m=3-np.cos(p).sum(1);A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G);H=ch@A;w=np.sqrt(m*m+np.sum(np.sin(p)**2,1));S=H/w[:,None,None];P=[(I+s*S)/2 for s in [1,-1]]
 h=np.where(m<0,np.sum(np.sin(p)**2,1)/(w-m),w+m)
 return w,P,I-1j*np.einsum('pa,aij->pij',np.sin(p)/h[:,None],G)
def pol(N,kint,p,w,P,Di):
 # normalized log Pf Hessian per volume in midpoint gauge Fourier frame
 k=np.array(kint)*2*np.pi/N;D=Di@ch
 Ld=-(P[0]@D@P[0]-P[1]@D@P[1])/4
 Lo=-(P[1]@D@P[0]-P[0]@D@P[1])/(4*w[:,None,None])
 out=np.zeros((4,4),complex)
 for i in range(4):
  C=ch@(np.cos(p[:,i])[:,None,None]*I-1j*np.sin(p[:,i])[:,None,None]*G[i])/4
  sea=(P[0]@C@P[1]+P[1]@C@P[0])/w[:,None,None]
  out[i,i]=tr(D@sea).sum()/2
 for s in [-1,1]:
  qgrid=np.rint(p*N/(2*np.pi)-.5).astype(int);q=np.ravel_multi_index(((qgrid+s*np.array(kint))%N).T,(N,)*4);wq,Pq,Dq=w[q],[P[0][q],P[1][q]],Di[q]@ch;mid=p+s*k/2
  B=np.array([ch@(np.sin(mid[:,i])[:,None,None]*I+1j*np.cos(mid[:,i])[:,None,None]*G[i])/2 for i in range(4)])
  Z=(P[0][None]@B@Pq[1][None]+P[1][None]@B@Pq[0][None])*2/(w+wq)[None,:,None,None]
  Zd=Z.conj().swapaxes(-1,-2);Bd=B.conj().swapaxes(-1,-2)
  DZ=D[None]@Z@Dq[None]
  out+=np.einsum('apij,bpji->ab',Ld[None]@Z,Zd)
  out+=np.einsum('apij,bpji->ab',Lo[None]@B,Zd)-np.einsum('apij,bpji->ab',Lo[None]@Z,Bd)
  out-=np.einsum('apij,bpji->ab',DZ,Zd)/8
 out=(out+out.T)/2*4/N**4
 return out
def run(N):
 p=(np.array(list(itertools.product(range(N),repeat=4)))+.5)*2*np.pi/N; w,P,Di=free(p);cache={};allpol={};maximag=0.;maxlong=0.;maxasym=0
 kgrid=list(itertools.product(range(-N//2,N//2),repeat=4))
 for k in kgrid:
  if not any(k):continue
  idx=np.argsort(np.abs(k));rep=tuple(np.abs(np.array(k))[idx]);S=np.zeros((4,4))
  for j,i in enumerate(idx):S[i,j]=1 if k[i]>=0 else -1
  if rep not in cache:
   K=pol(N,rep,p,w,P,Di);cache[rep]=K
   if len(cache)%20==0: print('progress',N,len(cache),flush=True)
  K=S@cache[rep]@S.T
  h=2*np.sin(np.pi*np.array(k)/N)
  maximag=max(maximag,np.max(np.abs(K.imag)));maxlong=max(maxlong,np.max(np.abs(K@h)))
  allpol[k]=K.real
 # independent direct orbit few
 rng=np.random.default_rng(42)
 for k in [kgrid[i] for i in rng.choice(len(kgrid),5,replace=False)]+[(0,0,0,1),(-N//2,-N//2,0,1)]:
  if any(k):
   K=pol(N,k,p,w,P,Di)
   maxasym=max(maxasym,np.max(np.abs(K-allpol[k])))
 print('N',N,'orbits',len(cache),'imag',maximag,'long',maxlong,'orbit direct',maxasym,flush=True)
 # highest f_{++} use native row; reflection partner bar(row) * temporal sign
 a=np.array([(G[i]@G[j]@Ci)[0,0] for i,j in plane]);b=np.conj(a)*np.array([-1 if j==3 else 1 for i,j in plane])
 print('row a,b',a,b,flush=True)
 # all real 10-spin2 channels from previous exact free checker
 def bas(s):return np.array([[1,0,0,0,0,s],[0,1,0,0,-s,0],[0,0,1,s,0,0]])/np.sqrt(2)
 WS=[]
 for s in [1,-1]:
  B=bas(s);WS+=[np.outer(B[i],B[i])-np.outer(B[2],B[2]) for i in [0,1]]+[np.outer(B[i],B[j])+np.outer(B[j],B[i]) for i,j in itertools.combinations(range(3),2)]
 R=np.diag([-1 if j==3 else 1 for i,j in plane])
 for d in range(1,N//2+1):
  D0=np.zeros((6,6),complex);D1=D0.copy();Dkin=D0.copy()
  for k,K in allpol.items():
   h=2*np.sin(np.pi*np.array(k)/N);co=np.cos(np.pi*np.array(k)/N);h2=h@h
   C=(I-np.outer(h,h)/h2)/h2
   cl=np.zeros((6,4),complex)
   for l,(i,j) in enumerate(plane):cl[l,j]=1j*h[i]*co[i]*co[j];cl[l,i]=-1j*h[j]*co[i]*co[j]
   ph=np.exp(2j*np.pi*k[3]*d/N)/N**4
   D0+=ph*cl@C@cl.conj().T;D1+=ph*cl@C@K@C@cl.conj().T;Dkin+=ph*cl@C@(h2*I-np.outer(h,h))@C@cl.conj().T
  assert np.max(abs(Dkin-D0))<1e-13
  v=a@D0@b;dv=a@D1@b
  G0=6*v*v;G1=12*v*dv
  # real W, reflected covariance D0 R, Wick contraction Tr(W D W D^T)
  D0r=D0@R;D1r=D1@R
  gr=np.array([6*np.trace(W@D0r@W@D0r.T) for W in WS])
  dr=np.array([12*np.trace(W@D1r@W@D0r.T) for W in WS])
  print('d',d,'cross',v,'deltaCross',dv,'G0',G0,'G1',G1,'ratio',G1/G0,'kinetic check',np.max(abs(Dkin-D0)),'real gram',gr.real,'ratios',np.real(dr/gr),flush=True)
for N in [10,12]:
 run(N)

```

N4/8 FFT explicit shift and finite-supported profile:
```python
import numpy as np,itertools,time
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4);G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1]);eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]])
plane=list(itertools.combinations(range(4),2))
def tr(x):return np.trace(x,axis1=-2,axis2=-1)
def free(p):
 m=3-np.cos(p).sum(1);A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G);H=ch@A;w=np.sqrt(m*m+np.sum(np.sin(p)**2,1));S=H/w[:,None,None];P=[(I+s*S)/2 for s in [1,-1]]
 h=np.where(m<0,np.sum(np.sin(p)**2,1)/(w-m),w+m)
 return w,P,I-1j*np.einsum('pa,aij->pij',np.sin(p)/h[:,None],G)
def pol(N,kint,p,w,P,Di):
 # normalized log Pf Hessian per volume in midpoint gauge Fourier frame
 k=np.array(kint)*2*np.pi/N;D=Di@ch
 Ld=-(P[0]@D@P[0]-P[1]@D@P[1])/4
 Lo=-(P[1]@D@P[0]-P[0]@D@P[1])/(4*w[:,None,None])
 out=np.zeros((4,4),complex)
 for i in range(4):
  C=ch@(np.cos(p[:,i])[:,None,None]*I-1j*np.sin(p[:,i])[:,None,None]*G[i])/4
  sea=(P[0]@C@P[1]+P[1]@C@P[0])/w[:,None,None]
  out[i,i]=tr(D@sea).sum()/2
 for s in [-1,1]:
  qgrid=np.rint(p*N/(2*np.pi)-.5).astype(int);q=np.ravel_multi_index(((qgrid+s*np.array(kint))%N).T,(N,)*4);wq,Pq,Dq=w[q],[P[0][q],P[1][q]],Di[q]@ch;mid=p+s*k/2
  B=np.array([ch@(np.sin(mid[:,i])[:,None,None]*I+1j*np.cos(mid[:,i])[:,None,None]*G[i])/2 for i in range(4)])
  Z=(P[0][None]@B@Pq[1][None]+P[1][None]@B@Pq[0][None])*2/(w+wq)[None,:,None,None]
  Zd=Z.conj().swapaxes(-1,-2);Bd=B.conj().swapaxes(-1,-2)
  DZ=D[None]@Z@Dq[None]
  out+=np.einsum('apij,bpji->ab',Ld[None]@Z,Zd)
  out+=np.einsum('apij,bpji->ab',Lo[None]@B,Zd)-np.einsum('apij,bpji->ab',Lo[None]@Z,Bd)
  out-=np.einsum('apij,bpji->ab',DZ,Zd)/8
 out=(out+out.T)/2*4/N**4
 return out

def run(N):
 p=(np.array(list(itertools.product(range(N),repeat=4)))+.5)*2*np.pi/N; w,P,Di=free(p);cache={}
 shape=(N,)*4;F0=np.zeros(shape+(6,6),complex);F1=F0.copy();Fs=F0.copy();A=1/(6*np.pi**2);kin=A*np.log(N)
 for k in itertools.product(range(-N//2,N//2),repeat=4):
  if not any(k):continue
  idx=np.argsort(np.abs(k));rep=tuple(np.abs(np.array(k))[idx]);S=np.zeros((4,4))
  for j,i in enumerate(idx):S[i,j]=1 if k[i]>=0 else -1
  if rep not in cache:cache[rep]=pol(N,rep,p,w,P,Di)
  K=(S@cache[rep]@S.T).real;h=2*np.sin(np.pi*np.array(k)/N);co=np.cos(np.pi*np.array(k)/N);h2=h@h;C=(I-np.outer(h,h)/h2)/h2;cl=np.zeros((6,4),complex)
  for l,(i,j) in enumerate(plane):cl[l,j]=1j*h[i]*co[i]*co[j];cl[l,i]=-1j*h[j]*co[i]*co[j]
  i=tuple(np.array(k)%N);F0[i]=cl@C@cl.conj().T;F1[i]=cl@C@K@C@cl.conj().T;Fs[i]=cl@C@(K+kin*(h2*I-np.outer(h,h)))@C@cl.conj().T
 B0=np.fft.ifftn(F0,axes=(0,1,2,3));B1=np.fft.ifftn(F1,axes=(0,1,2,3));Bs=np.fft.ifftn(Fs,axes=(0,1,2,3))
 a=np.array([(G[i]@G[j]@Ci)[0,0]for i,j in plane]);b=np.conj(a)*np.array([-1 if j==3 else 1 for i,j in plane])
 v=np.einsum('i,...ij,j->...',a,B0,b);dv=np.einsum('i,...ij,j->...',a,B1,b);ds=np.einsum('i,...ij,j->...',a,Bs,b)
 print('N',N,'explicit shift max',np.max(abs(Bs-B1-kin*B0)),flush=True)
 for d in [N//4,N//2]:
  for spatial in [0,N//4]:
   # nonlocal profile average of local O, not product of smeared F.
   r=np.array([0,0,0,d]);e=np.array([spatial,0,0,0])
   rlist=[tuple((r+i*e)%N) for i in [-1,0,0,1]]
   g0=np.mean([6*v[x]**2 for x in rlist]);g1=np.mean([12*v[x]*dv[x] for x in rlist]);gs=np.mean([12*v[x]*ds[x] for x in rlist])
   print('shape',N,d,spatial,'G0 N8',g0.real*N**8,'ratio',g1.real/g0.real,'sub',gs.real/g0.real,'difference',gs.real/g0.real-g1.real/g0.real-2*kin,flush=True)
for N in [4,8]:run(N)

```

## N12 final and matched-scale comparison
Full run 209 orbit, max imaginary1.44e−19, Πhatk8.39e−14, direct orbit discrepancy1.06e−14, all 10 real spin2 channel axial coefficients agree. d1..6 v=[−.02630594110973015,.038946715444128616,.008424164411508468,.0024263623615896476,.001016929892220343,.0007306155984757637]; δv=[−.00027299799324108473,.0004669057337171956,.00011471637034418433,.000024734627668914952,.0000059610361743348325,.000002754274829152676]. A_N=[.02075561502265411,.023976642363436253,.02723507394691095,.02038823883890937,.011723593179702159,.007539600399714275]. S_N half=.09146416139879304; finite fundamental reference-subtracted half=.00406017619489985. Half N^8G0=1377.143190100984, versus N4 2400,N6 2793.0454031882236,N8 2148.24571931075,N10 1646.4439160567545. Tree rescaled variation still substantial; shape log stabilization cannot be a physical continuum claim.
Expected doubling contribution −2Alog2=−.02341016425756096. Actual doubling residual (after subtracting this prediction) for matched d fractions: N4→8 d1→2 +.02992332842982481, d2→4 +.024467410700270885; N6→12 d1→2 +.026875921395529512, d2→4 +.019664351529583613, d3→6 +.002488951678693785. Last raw difference −.020921212578867174 close to expected compared to earlier half pair but finite effects unresolved. Fixed d2 raw A_N6/8/10/12=.02413405157,.02403397041,.02399241123,.02397664236. All jobs exit0; no N16 run started (estimated cost substantially higher with ~494 orbits ×65536 p), no ongoing processes or branch edits.

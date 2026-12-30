# Closed overlap Majorana Pfaffian contribution to bare spin-(2,0) Gram (Dec 27)

Research-only. Exact finite AP overlap determinant Hessian at flat links, periodic free Gaussian gauge field with zero/toron mode excluded, linear clover source. Closed fermion-loop contribution only to coefficient of canonical g², not full gauge integration, physical source renormalization, or continuum κ. No repository or score changes.

## Polarization matrix
Conventions as np-overlap-Pfaffian-vacuum-polarization-dec27.md. V=N⁴, gauge U=exp(iσ^a g A^a/2), β=4/g², conventional S_W=Σ(2−TrU_p)/2. A midpoint Fourier basis A_mu(x)=Σ_k exp(ik·(x+μ/2)) A_mu(k), k=2π Z/N, fermion p AP all axes. LogPf quadratic = (1/2) V Σ_{k,a} A^a(-k)^T Π(k) A^a(k) before g² (matrices at k and -k use the lifted midpoint convention). Color isotropic. For a real cosine mode with 2k≠0, L2=[t²]logPf = V a^TΠ(k)a/4. Compute Π by replacing B,C of earlier proof with four direction B_mu and diagonal C_mu, extract bilinear sea, diag, off, bubble. Specifically D= D0^-1 Γ, Ld=−(P+ D P+−P− D P−)/4, Lo=−(P− D P+−P+ D P−)/(4ω). For μν, L2 matrix is symmetrized over directions:
sea diagonal tr(D S2_sea)/2,
diag Σ_q tr(Ld Z_mu Z_nu†),
off Σ_q tr[Lo(B_mu Z_nu†−Z_mu B_nu†)],
bubble −1/8 Σ_q tr[D Z_mu D_q Z_nu†].
Multiply by 4/V. All actual AP p and both q=p±k included. Hermitian real symmetric in midpoint frame follows reality and hypercubic full inversion. Gauge invariance gives Π(k) hatk=0, hatk_mu=2 sin(k_mu/2).

At selfinverse k, do not physically send a cosine along arbitrary midpoint orientation (it may vanish). Derive matrix using formal independent complex e^{±ik(x+μ/2)} sources and mixed derivative; even if ordinary site phase equal they differ by direction phases. The same bilinear Hessian formula is valid. Actual physical cosine along k_mu=0 directions or sine along k_mu=π directions has coefficient V a^TΠ a/2 instead of V/4. Mixed components use the exact midpoint reality condition and signed representatives k∈[−π,π). Symmetry orbit reduction by permutations and reflections on lifted k; if crossing Nyquist, sign on affected midpoint component must accompany momentum representative. Direct nonlinear dense real-space Wilson checks below test selfinverse normalization independently.

## Closed-loop correction to gauge and curvature covariance
At canonical Gaussian order, S=1/2Σ F² ⇒ C(k)=P_T(k)/hatk² (nonzero k), P_T=I−hatk hatk^T/hatk². With positive logPf insertion in weight, normalized covariance correction [g²]C_g = C Π C; sign follows Gaussian connected moment, vacuum disconnected subtraction retained. No gauge, ghost, Haar, collar, nonlinear sources or torons contribute to this lane. For plane μ<ν use exact linear clover
D_{μν,j}(k)= i cos(k_mu/2)cos(k_nu/2)(hatk_mu δ_{νj}−hatk_nu δ_{μj}).
Previous raw clover sign − cancels in pair, and overall raw/canonical factor cancels normalized shape. Let
B0(r)=V^-1 Σ_{k≠0} e^{ik·r} D C D†,
B1(r)=V^-1 Σ_{k≠0} e^{ik·r} D CΠC D†.
Right reflection multiplies plane F_i4 by −1. Native highest f=(γμγν C^-1)_{00} uses plane order (12,13,14,23,24,34), row a=(0,1,i,−i,1,0). Reflected conjugate row b=(0,1,i,i,−1,0), from complex conjugation times reflection sign. Set v=a^T B0 b, δv=a^T B1 b. The O=Σ_color f_a² connected diagonal Gram at time separation r=d e4 is G0=2·3 v² and closed-loop G1=4·3 v δv, so G1/G0=2δv/v (provided v≠0). Self-contractions vanish for highest null polarization by hypercubic covariance, also for real tracefree spin2 channels; alternatively explicitly centered connected Gram. Wick correction one of two gauge lines; normalized Gaussian vacuum canceled exactly.

For any real spin2 symmetric matrix W in orthonormal Hodge basis, G0=6Tr(W B0 R W (B0 R)^T), G1=12Tr(W B1 R W (B0 R)^T), R plane reflection. Tested all ten previously used diagonal tracefree and symmetric offdiag Hodge channels, both chiralities; all axial ratios equal as expected by cubic symmetry of B0/B1. Finite lattice axial free v can be negative at d1 due severe clover artifacts; Gram square is positive. Do not use these as continuum positivity estimates.

Exact local kinetic subtraction: Π→Π+c hatk²P_T gives CΠC→CΠC+cC; hence G1/G0 shifted by 2c for every shape. Relative profile coefficient (G1/G0)(r2)−(G1/G0)(r1) independent of local kinetic normalization, including subtraction of old stationary drift. Numerical covariance identity C(hatk²P_T)C=C checked ≤8.7e−18 after Fourier/clover contraction. Same cancellation holds smeared profiles because B0 scales multiplicatively and all Wick terms have two lines.

## Deterministic results
N4 14 nonzero orbits, max Πimag1.30e−18, max longitudinal9.33e−15, direct random orbit discrepancy1.19e−15.
N6 34 orbits, imag7.93e−19, longitudinal1.77e−14, orbit7.04e−15.
N8 69 orbits, imag5.29e−19, longitudinal3.95e−14, orbit7.12e−15.
Each nonzero momentum used, no stochastic integration.

| N | d | v | δv | G0 | G1/G0 |
|---|---:|---:|---:|---:|---:|
|4|1|−.01875|−.00016425755846332285|.002109375|.017520806236087764|
|4|2|.078125|.000859240048234493|.03662109375|.021996545234803024|
|6|1|−.02584745501412157|−.0002650770915825436|.00400854558424223|.0205108852254677|
|6|2|.041065493148826474|.0004955383646367056|.010118248365337885|.024134051566886715|
|6|3|.01664785831452499|.000236905790991809|.0016629071187629933|.02846081297858145|
|8|1|−.026247101079542923|−.00027157225971594947|.00413346189047846|.020693505076460714|
|8|2|.039200149141456045|.00047106761223436226|.009219910156274382|.024033970408351615|
|8|3|.00915412062584526|.00012411998023253128|.0005027875465951536|.027117838032873962|
|8|4|.004619621611304162|.000053249897127971416|.00012804542298977076|.02305379167751295|

Relative d:d1 coefficients N4 d2 +.00447573899871526; N6 d2 +.003623166341419015,d3 +.00794992775311375; N8 d2 +.003340465331890901,d3 +.006424332956413248,d4 +.002360286601052236. Small point separations and half-circumference not continuum dilations; no fit or universal log assertion from these. For comparison, formal continuum massless log multiplier Π∝hatk² log|k| would shift a true dilation by −2 A log(d2/d1), A=1/(6π²), only after common regulator, cutoff-first/volume controls, and shape limit. That is not established by this point data.

Independent dense nonlinear 2³×4 charged Wilson hop, exact eigensign at t±.001:
nonselfinverse k=(0,0,0,1) e1 cos L2=.04910395812977984, finite diff .049104007970868224; selfinverse k=(0,0,0,2) e1 cos L2=.24967405273293036, finite diff .24967408940312907; e2 same; e4 sine longitudinal −1.25e−14 vs finite diff −1.07e−8 roundoff. Mixed Nyquist k=(1,0,0,2) cos e2=.5533264576288563 vs .553326472640947; sine e4=.2729977873355519 vs .27299768667887747; sine e1+e4 longitudinal −3.5e−15 vs −7.99e−9 roundoff. All expected finite-t O(t²) errors. These independently establish selfinverse phase convention/scalar factor.

## Reproduction code

```python
import numpy as np,itertools,time
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4);G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1]);eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]])
plane=list(itertools.combinations(range(4),2))
def tr(x):return np.trace(x,axis1=-2,axis2=-1)
def free(p):
 m=3-np.cos(p).sum(1);A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G);H=ch@A;w=np.sqrt(m*m+np.sum(np.sin(p)**2,1));S=H/w[:,None,None];P=[(I+s*S)/2 for s in [1,-1]]
 return w,P,np.linalg.inv((I+ch@S)/2)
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
  wq,Pq,Dq=free(p+s*k);mid=p+s*k/2;Dq=Dq@ch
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
for N in [4,6,8]:
 run(N)

```

Dense phase validation:
```python
import numpy as np,itertools,time
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4);G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1]);eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]])
plane=list(itertools.combinations(range(4),2))
def tr(x):return np.trace(x,axis1=-2,axis2=-1)
def free(p):
 m=3-np.cos(p).sum(1);A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G);H=ch@A;w=np.sqrt(m*m+np.sum(np.sin(p)**2,1));S=H/w[:,None,None];P=[(I+s*S)/2 for s in [1,-1]]
 return w,P,np.linalg.inv((I+ch@S)/2)
def pol(N,kint,p,w,P,Di):
 N=np.asarray(N)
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
  wq,Pq,Dq=free(p+s*k);mid=p+s*k/2;Dq=Dq@ch
  B=np.array([ch@(np.sin(mid[:,i])[:,None,None]*I+1j*np.cos(mid[:,i])[:,None,None]*G[i])/2 for i in range(4)])
  Z=(P[0][None]@B@Pq[1][None]+P[1][None]@B@Pq[0][None])*2/(w+wq)[None,:,None,None]
  Zd=Z.conj().swapaxes(-1,-2);Bd=B.conj().swapaxes(-1,-2)
  DZ=D[None]@Z@Dq[None]
  out+=np.einsum('apij,bpji->ab',Ld[None]@Z,Zd)
  out+=np.einsum('apij,bpji->ab',Lo[None]@B,Zd)-np.einsum('apij,bpji->ab',Lo[None]@Z,Bd)
  out-=np.einsum('apij,bpji->ab',DZ,Zd)/8
 out=(out+out.T)/2*4/np.prod(N if N.ndim else np.repeat(N,4))
 return out
shape=(2,2,2,4); sites=list(itertools.product(*(range(n)for n in shape))); ix={x:i for i,x in enumerate(sites)}; V=len(sites); IC=np.eye(4*V)
def dense(t,kint,a,sine=False):
 k=2*np.pi*np.array(kint)/shape
 W=3*IC.astype(complex)
 for x in sites:
  for mu in range(4):
   y=list(x);y[mu]=(y[mu]+1)%shape[mu];y=tuple(y);i=4*ix[x];j=4*ix[y];sg=-1 if x[mu]==shape[mu]-1 else 1
   phase=t*a[mu]*(np.sin(k@x+k[mu]/2) if sine else np.cos(k@x+k[mu]/2));u=np.exp(1j*phase)
   W[i:i+4,j:j+4]+=sg*(G[mu]-I)*u/2
   W[j:j+4,i:i+4]+=sg*(-G[mu]-I)*u.conjugate()/2
 chb=np.kron(np.eye(V),ch);ev,U=np.linalg.eigh(chb@W);D=(IC+chb@(U*np.sign(ev))@U.conj().T)/2
 return np.linalg.slogdet(D)[1]

for k in [(0,0,0,1),(0,0,0,2),(1,0,0,2)]:
 p=(np.array(list(itertools.product(*(range(n)for n in shape))))+.5)*2*np.pi/shape
 w,P,Di=free(p);K=pol(shape,k,p,w,P,Di)
 for a,sin in [((1,0,0,0),False),((0,1,0,0),False),((0,0,0,1),True),((1,0,0,1),True)]:
  if k==(0,0,0,1) and sin:continue
  # when selfinverse, use cos components k_mu=0, sin components k_mu=pi.
  az=np.array(a);nyq=np.array(k)*2==np.array(shape)
  if k!=(0,0,0,1):az=az*(nyq if sin else ~nyq)
  if not any(az):continue
  m=dense(0,k,az,sin)
  t=.001;fd=(dense(t,k,az,sin)+dense(-t,k,az,sin)-2*m)/(2*t*t)
  expect=(az@K@az).real*np.prod(shape)/(4 if k==(0,0,0,1) else 2)
  print(k,az,sin,expect,fd,fd-expect)

```

# Fully reduced octant transform, low-memory neutral coefficient for N64/N80
Research-only continuation of exact closed finite bare neutral Fierz coefficient. Same fixed-N β-first free Gaussian response; no physical extrapolation.
 
## Further memory and transform reductions
AP physical real R0 from DCT/DST on positive momentum half cube only. Instead of expanding R0 full coordinate torus, map each requested spatial fundamental-region coordinate to its positive-half coordinate and parity: for odd α, index min(x,N−x)−1 (zero at x=0), positive mirror; for even axes, min(x,N−x), zero at x=M, negative mirror upper half. AP wrap incurs (−1)^floor((x+shift)/N). Isotropic Rα by permuting Q half transform. Evaluate only needed shifted region entries directly. Accumulate three representative spin pairs with exact spatial parity (ordinary even/odd, shifted-even x→−1−x for link μ). N64 production uses full spatial expansion only at final per separation, temporal half rFFT, in-place conjugation/normalization, first spatial axis slabs for weighted norms and longitudinal projection, no global λ or full momentum arrays, direct checks chunked 131072 p.
   
Even more compact final transform for N80 onward: real hat b spatial region parity implies Fourier transforms DCT-I for ordinary even axis σ, DST-I for ordinary odd axes, DCT-II for shifted-even link μ. For DST-I attach Fourier factor −i (then conjugate for b); for DCT-II shifted-even attach e^{iπkμ/N} (conjugate for b), Nyquist zero. Temporal real FFT. Thus only positive momentum octant (M+1)^4 stored (spatial endpoints restored zero as appropriate); each momentum reflection pair weighted2, endpoints0/M weight1, in all four axes. Spatial permutations reconstruct all twelve spin/link components on that octant; summed pseudo-vector norm and squared longitudinal response invariant under sign reflections. Direct samples lifted at arbitrary signed momentum: temporal sign via global conjugation, reflected spatial μ anchor exp(−ik_μ) factor, reflected other axes negative except σ. This avoids full rFFT arrays; ≈16× final memory. 
   
Validation N12 direct exact normal [9.22004259858853e−5,4.10277268409191e−5,1.68428187692537e−5], fully octant values agree <1e−19; direct reconstructed b residual5.85e−19, reality1.92e−20, transverse7.48e−19. Half-spectrum/slab version similarly direct samples5.61e−19, reality1.13e−18, transverse2.08e−18. Exact 73-node split Gauss analytic derivative bound1.9513746e−19 plus tail2.1241771e−18; float separately tested. 
   
## N64 production
Current session51509, r12/16/24, half-spectrum/slab code. At last poll54/73 quadrature (~119.7s), no final scalars yet. N80 queued sequential after N64, use octant final to limit memory. 
   
## Standalone recommended octant code (N80 etc)
```python

import numpy as np,itertools,os,math,time
from numpy.polynomial.legendre import leggauss
from scipy import fft as spfft
np.set_printoptions(precision=16)
N=int(os.getenv("N","32"));shape=(N,)*4;V=N**4
seps=np.array([int(x)for x in os.getenv("SEPS","8,12,16").split(",")]);assert np.all((seps>0)&(seps<=N//2))
M=N//2
# positive AP momentum cube, signs reflected in physical coordinate transforms.
qp=(2*np.arange(M)+1)*np.pi/N
cs=np.cos(qp);sn=np.sin(qp)
BB=3-cs[:,None,None,None]-cs[None,:,None,None]-cs[None,None,:,None]-cs[None,None,None,:]
oo=np.sqrt(BB*BB+sn[:,None,None,None]**2+sn[None,:,None,None]**2+sn[None,None,:,None]**2+sn[None,None,None,:]**2)
fhalf=sn[:,None,None,None]/(oo+BB)
def QDCT(t):
 Q=fhalf*np.exp(-t*oo)
 R=spfft.dst(Q,type=2,axis=0,workers=2)
 for ax in (1,2,3):R=spfft.dct(R,type=2,axis=ax,workers=2,overwrite_x=True)
 return -R
eps=np.zeros((4,4,4,4))
for ids in itertools.permutations(range(4)):eps[ids]=(-1)**sum(ids[i]>ids[j]for i in range(4)for j in range(i+1,4))
# Representatives under spatial permutations (σ,μ), multiplicity6,3,3.
rep=[(0,1),(3,0),(0,3)]
pairs=[(sig,mu,*[j for j in range(4)if j not in(sig,mu)])for sig,mu in rep]
# Positive spatial permutations preserve time separation, axial pseudovector det parity.
maps={}
for j,(sig,mu) in enumerate(rep):
 for pi in itertools.permutations(range(3)):
  p4=pi+(3,);target=(p4[sig],p4[mu]);inv=tuple(np.argsort(p4));sgn=(-1)**sum(pi[a]>pi[b]for a in range(3)for b in range(a+1,3))
  maps[target]=(j,inv,sgn)
assert len(maps)==12
intervals=[(0.,4.,35),(4.,8.5,17),(8.5,20.,21)]
nodes=[];weights=[];err=0.
for a,b,n in intervals:
 x,w=leggauss(n);nodes.extend(a+(b-a)*(x+1)/2);weights.extend(w*(b-a)/2)
 zz=max(2,min(14,2*n/a if a else 14))
 loge=(2*n+1)*math.log(b-a)+2*n*math.log(zz)-a*zz+4*math.lgamma(n+1)-math.log(2*n+1)-3*math.lgamma(2*n+1)
 err+=math.exp(loge)



# Fα(x)= i exp(iπ Σx/N) Rα(x), with R real and AP in coordinate x.
# By parity Rα(-x)=-Rα(x). The two AP phase factors in cross-correlation cancel,
# leaving real accumulated Fourier coefficients; AP shifts must retain seam minus signs.

# Real response is spatial-reflection covariant in link-anchored coordinate x:
# j=mu: hat b(-x_j-1)=+hat b(x_j) (shifted even);
# j=sigma!=mu: hat b(-x_j)=+hat b(x_j) (ordinary even);
# j neither: hat b(-x_j)=-hat b(x_j) (ordinary odd).
M=N//2
regions=[];acc=[]
for sig,mu in rep:
 inds=[]
 for ax in range(3):
  if ax==mu:inds.append(np.arange(M))
  elif ax==sig:inds.append(np.arange(M+1))
  else:inds.append(np.arange(1,M))
 inds.append(np.arange(N))
 regions.append(inds)
 acc.append(np.zeros((len(seps),)+tuple(len(x)for x in inds),float))

def region_get(Q,alpha,inds,mu=None,dt=0):
 shifts=np.zeros(4,dtype=int);shifts[3]=dt
 if mu is not None:shifts[mu]+=1
 ix=[];signs=[]
 for ax in range(4):
  raw=inds[ax]+shifts[ax];x=raw%N;mirror=np.minimum(x,N-x)
  sg=(-1.0)**np.floor_divide(raw,N)
  if ax==alpha:
   ii=np.clip(mirror-1,0,M-1);sg=sg*(x!=0)
  else:
   ii=np.clip(mirror,0,M-1);sg=sg*np.where(x>M,-1.,1.)*(x!=M)
  ix.append(ii)
  sh=[1]*4;sh[ax]=len(sg);signs.append(sg.reshape(sh))
 out=Q.swapaxes(0,alpha)[np.ix_(*ix)]
 for sg in signs:out*=sg
 return out
def expand_hat(field,sig,mu):
 ix=[];signs=[];x=np.arange(N)
 for ax in range(3):
  if ax==mu:ii=np.minimum(x,N-1-x);sg=np.ones(N)
  elif ax==sig:ii=np.minimum(x,N-x);sg=np.ones(N)
  else:ii=np.clip(np.minimum(x,N-x)-1,0,M-2);sg=np.where(x>M,-1.,1.)*(x!=0)*(x!=M)
  ix.append(ii);sh=[1]*4;sh[ax]=N;signs.append(sg.reshape(sh))
 ix.append(x)
 out=field[np.ix_(*ix)]
 for sg in signs:out*=sg
 return out
t0=time.time()
for iz,(t,w) in enumerate(zip(nodes,weights)):
 Q=QDCT(t)
 for k,(sig,mu,a,b) in enumerate(pairs):
  inds=regions[k]
  Ra=region_get(Q,a,inds);Rb=region_get(Q,b,inds)
  Rma=region_get(Q,a,inds,mu=mu);Rmb=region_get(Q,b,inds,mu=mu)
  for j,r in enumerate(seps):
   X=Ra*region_get(Q,b,inds,mu=mu,dt=-int(r))-Rb*region_get(Q,a,inds,mu=mu,dt=-int(r))
   Y=Rma*region_get(Q,b,inds,dt=-int(r))-Rmb*region_get(Q,a,inds,dt=-int(r))
   acc[k][j]+=w*eps[a,mu,b,sig]*(X+Y)/(2*V)
 if iz in [0,17,35,53,len(nodes)-1]:print("progress",N,iz+1,"/",len(nodes),"sec",time.time()-t0,flush=True)
del Q,Ra,Rb,Rma,Rmb,X,Y

print("DCT half-cube and spatial region accumulation",sum(a.size for a in acc),"vs",len(seps)*3*V,flush=True)

# Reduced real-to-complex transform directly on spatial parity region.
# Spatial ordinary-even DCT-I, odd DST-I (phase -i), shifted-even DCT-II (phase e^{iπkμ/N}).
# Then temporal rFFT; conjugate and divide V gives b on positive four-dimensional octant.
half=M+1;kk=np.arange(half);w1=1-np.exp(2j*np.pi*kk/N);lam1=abs(w1)**2
kw=np.ones(half);kw[1:-1]=2.
weight=kw[:,None,None,None]*kw[None,:,None,None]*kw[None,None,:,None]*kw[None,None,None,:]
lam=lam1[:,None,None,None]+lam1[None,:,None,None]+lam1[None,None,:,None]+lam1[None,None,None,:]
invla=np.divide(1.,lam,out=np.zeros_like(lam),where=lam>1e-12);del lam
def transform_region(field,sig,mu):
 Q=field.copy();odd=0
 for ax in range(3):
  if ax==mu:Q=spfft.dct(Q,type=2,axis=ax,workers=2,overwrite_x=True)
  elif ax==sig:Q=spfft.dct(Q,type=1,axis=ax,workers=2,overwrite_x=True)
  else:Q=spfft.dst(Q,type=1,axis=ax,workers=2,overwrite_x=True);odd+=1
 out=spfft.rfft(Q,axis=3,workers=2);del Q
 np.conjugate(out,out=out);out*=((1j)**odd)/V
 if mu<3:
  sh=[1]*4;sh[mu]=M
  out*=np.exp(-1j*np.pi*np.arange(M)/N).reshape(sh)
 # Insert spatial zeros at omitted Nyquist or odd endpoints.
 for ax in range(3):
  if ax==sig:continue
  zs=list(out.shape);zs[ax]=1;z=np.zeros(zs,dtype=complex)
  if ax==mu:out=np.concatenate((out,z),axis=ax)
  else:out=np.concatenate((z,out,z),axis=ax)
 assert out.shape==(half,)*4
 return out
def sample_reduced(reps,sig,mu,k0):
 j,inv,sgn=maps[(sig,mu)];k=np.asarray(k0).copy();conj=False
 if k[3]>M:k=(-k)%N;conj=True
 # b(Tk)=detT sσ sμ e^{-ik'_μ δ} b(k) for reflected μ anchor.
 # To lift from positive k, each reflected spatial coordinate j gives - sign unless j==σ or μ.
 fac=sgn+0j
 for ax in range(3):
  if k[ax]>M:
   if ax==mu:fac*=np.exp(-2j*np.pi*k[ax]/N)
   elif ax!=sig:fac*=-1
   k[ax]=N-k[ax]
 val=fac*reps[j].transpose(inv)[tuple(k)]
 return val.conj()if conj else val
norm=np.zeros(len(seps));maxre=maxtr=maxdirect=0.
def direct_chunked(k0,r,testpairs,chunk=131072):
 kval=2*np.pi*np.asarray(k0)/N;sums=np.zeros(len(testpairs),complex)
 for start in range(0,V,chunk):
  stop=min(V,start+chunk);qind=np.stack(np.unravel_index(np.arange(start,stop),shape),axis=1)
  q=(2*qind+1)*(np.pi/N);p=q+kval
  sq=np.sin(q);sp=np.sin(p);Bq=3-np.sum(np.cos(q),axis=1);Bp=3-np.sum(np.cos(p),axis=1)
  eq=np.sqrt(Bq*Bq+np.sum(sq*sq,axis=1));ep=np.sqrt(Bp*Bp+np.sum(sp*sp,axis=1))
  den=(eq+ep)*(eq+Bq)*(ep+Bp);phase=np.exp(-1j*q[:,3]*r)/V
  for j,(sig,mu) in enumerate(testpairs):
   a,beta=[a for a in range(4)if a not in(sig,mu)]
   vb=(np.exp(1j*q[:,mu])+np.exp(-1j*p[:,mu]))/2
   sums[j]+=np.sum(phase*eps[a,mu,beta,sig]*(sp[:,a]*sq[:,beta]-sp[:,beta]*sq[:,a])*vb/den)
 return sums

for j,r in enumerate(seps):
 reps=[transform_region(acc[n][j],sig,mu)for n,(sig,mu)in enumerate(rep)]
 totalnorm=sum(mult*np.sum(abs(reps[k])**2*invla*weight)for k,mult in enumerate([6,3,3]))
 correction=0.
 for sig in range(4):
  tr=np.zeros((half,)*4,complex)
  for mu in range(4):
   if mu==sig:continue
   n,inv,sgn=maps[(sig,mu)];sh=[1]*4;sh[mu]=half
   tr+=sgn*reps[n].transpose(inv)*w1.reshape(sh)
  maxtr=max(maxtr,np.max(abs(tr)));correction+=np.sum(abs(tr)**2*invla**2*weight);del tr
 norm[j]=192/V*(totalnorm-correction)
 rng=np.random.default_rng(147+N)
 ks=np.vstack((rng.integers(0,N,size=(2,4)),np.eye(4,dtype=int)[:1],np.ones((1,4),int)*N//2))
 for i,k0 in enumerate(ks):
  testpairs=rep if i%2==0 else [(2,0),(1,3),(3,2)]
  vals=direct_chunked(k0,r,testpairs)
  for exact,(sig,mu) in zip(vals,testpairs):
   val=sample_reduced(reps,sig,mu,k0);minus=sample_reduced(reps,sig,mu,(-k0)%N)
   maxdirect=max(maxdirect,abs(exact-val));maxre=max(maxre,abs(minus-val.conj()))
 print("completed r",int(r),"normal",norm[j],"reality sample",maxre,"transverse",maxtr,"sample",maxdirect,"sec",time.time()-t0,flush=True)
 del reps
# Free P and L via spatial slices only.
p=(2*np.arange(N)+1)*np.pi/N;c=np.cos(p);s=np.sin(p)
cs=c[:,None,None]+c[None,:,None]+c[None,None,:]
ss=s[:,None,None]**2+s[None,:,None]**2+s[None,None,:]**2
c12=c[:,None,None]*c[None,:,None]
P03=np.zeros(len(seps));L=np.zeros(len(seps))
for i in range(N):
 BB=3-cs-c[i];oo=np.sqrt(BB*BB+ss+s[i]**2);hh=oo+BB
 P03-=s[i]*np.sin(seps*p[i])*np.sum(1/hh)/V
 L+=s[i]*np.sin(seps*p[i])*np.sum(c12/(oo*hh*hh))/V
M0=3*P03**2;harm=48*L*L/V;ratio=(norm+harm)/(4*M0);Pcont=1/(np.pi**2*seps.astype(float)**3)
print("FINAL N",N,"seps",seps,"P03",P03,"P03/infinite leading",-P03/Pcont,"M0",M0,flush=True)
print("norm",norm,"harm",harm,"L",L,"total",norm+harm,"ratio beta(1-R)",ratio,"ratio per g²",ratio/4,flush=True)
print("norm*r^6",norm*seps.astype(float)**6,"norm coeff divided log",norm*seps.astype(float)**6/np.log(seps),"harm frac",harm/(norm+harm),flush=True)
print("checks reality",maxre,"transverse",maxtr,"direct reconstructed sample residual",maxdirect,"Gauss bound",err,"tail",math.exp(-40)/2,"sec",time.time()-t0,flush=True)

```

## N64 FULL r12/16/24, half-spectrum/slab implementation
Cnorm [5.7368392335232665e−8,1.1318842430861827e−8,1.3060865328646216e−9], Ch [4.6237323573678938e−11,2.5163523995791314e−11,1.1303625661897116e−11], total βΔ [5.7414629658806344e−8,1.1344005954857618e−8,1.3173901585265188e−9]. P03 [−6.3484917115307462e−5,−2.5979133060161877e−5,−8.2210319291599874e−6], χ [1.0827147180050465,1.0502298254829965,1.1216563141413916], M0 [1.2091004103412373e−8,2.0247460636727877e−9,2.0275609794080395e−10]. β(1−R) [1.1871352694893749,1.4006702072901134,1.6243533140383526], Cnorm*d⁶ [.1713011016187274,.1898986643325339,.249597023343951], log quotient [.0689366345545986,.0684914653259961,.0785376952902727]. L [.0040200890455973,.0029656852686134,.0019876879854116], harm fractions [.0805323%,.2218222%,.8580317%]. Reality1.08473e−19, transverse1.36704e−19, direct streamed samples4.16058e−19. Quadrature 151.3s; total296.5s. Region accumulator18,278,592 vs150,994,944 coefficients. N48→64 fixed r12 raw ratio +.322%, r16 +1.597%; normal both slightly decrease, denominator still finite. N64 session51509 completed. N80 octant r12/16 session64728 active, sequential after N64.

## Independent free P03 long-box scan (chunked spatial slices)
χ=−π²d³P03, at d12/16/24:
N64 [1.082714718005047,1.050229825482996,1.121656314141392]; N80 [1.081680264906806,1.044182861532818,1.042947613580343]; N96 [1.081440455640083,1.042801253180403,1.025962606177428]; N128 [1.081342367885254,1.042240796824203,1.019275795458611]; N160 [1.081326844470305,1.042152642783370,1.018245750207875]. Lattice analytic χ∞=1+10/d²+O(d^-4) gives d24 leading1.0173611. Thus d12/16 at N64 already close to deperiodized free denominator, while d24 at N64 remains ~10% above N160. This explains some raw ratio suppression relative to ordinary log quotient, but Cnorm still has separate period and lattice effects. No extrapolation from N160 to exact infinite volume. Free scan completed with bounded p4-slice arithmetic.

## Further exact temporal midpoint reduction (for even separation)
For temporal displacement rvec=x−y=−d e4, R†=−R and real pseudovector Γγ Hermitian-sign structure plus antisymmetric color ad imply b(k;−rvec)=−exp(i k·rvec)b(k;rvec). Under time reflection T, b(Tk;Tr)=det(T)sσsμ exp(−i k'_μ δ_{μ4}) b(k;rvec). Combining gives b(Tk;rvec)=sσsμ exp(−ik4(d−δ_{μ4})) b(k;rvec). Fourier hat b therefore has parity hat b(d−δ_{μ4}−z)=sσsμ hat b(z). For even d: spatial-spatial ordered pair even about d/2 integer, time-output/spatial-link odd about d/2 integer, spatial-output/time-link odd about (d−1)/2 half-integer. Accumulate only t=0..M even integer, 1..M−1 odd integer, or0..M−1 shifted odd half-integer coordinates around d/2. Temporal transform DCT-I, DST-I or DST-II respectively, with Fourier phase exp(+ik4 center) in b (conjugated forward transform) and factor +i for odd. Insert temporal omitted zero endpoints. Now all-four-axis trigonometric transforms and region accumulation ~V/16, positive octant final. No full temporal rFFT. N12 even d2/4 reproduced previous direct norms; d6 half-period extra check valid, direct sampled residual5.85e−19, transverse6.51e−19, reality4.79e−21, accumulator9810 vs186624 coefficients. This can accelerate N96+ next wake. Current N80 r12/16 uses already validated spatial region+temporal rFFT (no redundant restart). Standalone code for even separations:
```python

import numpy as np,itertools,os,math,time
from numpy.polynomial.legendre import leggauss
from scipy import fft as spfft
np.set_printoptions(precision=16)
N=int(os.getenv("N","32"));shape=(N,)*4;V=N**4
seps=np.array([int(x)for x in os.getenv("SEPS","8,12,16").split(",")]);assert np.all((seps>0)&(seps<=N//2)&(seps%2==0))
M=N//2
# positive AP momentum cube, signs reflected in physical coordinate transforms.
qp=(2*np.arange(M)+1)*np.pi/N
cs=np.cos(qp);sn=np.sin(qp)
BB=3-cs[:,None,None,None]-cs[None,:,None,None]-cs[None,None,:,None]-cs[None,None,None,:]
oo=np.sqrt(BB*BB+sn[:,None,None,None]**2+sn[None,:,None,None]**2+sn[None,None,:,None]**2+sn[None,None,None,:]**2)
fhalf=sn[:,None,None,None]/(oo+BB)
def QDCT(t):
 Q=fhalf*np.exp(-t*oo)
 R=spfft.dst(Q,type=2,axis=0,workers=2)
 for ax in (1,2,3):R=spfft.dct(R,type=2,axis=ax,workers=2,overwrite_x=True)
 return -R
eps=np.zeros((4,4,4,4))
for ids in itertools.permutations(range(4)):eps[ids]=(-1)**sum(ids[i]>ids[j]for i in range(4)for j in range(i+1,4))
# Representatives under spatial permutations (σ,μ), multiplicity6,3,3.
rep=[(0,1),(3,0),(0,3)]
pairs=[(sig,mu,*[j for j in range(4)if j not in(sig,mu)])for sig,mu in rep]
# Positive spatial permutations preserve time separation, axial pseudovector det parity.
maps={}
for j,(sig,mu) in enumerate(rep):
 for pi in itertools.permutations(range(3)):
  p4=pi+(3,);target=(p4[sig],p4[mu]);inv=tuple(np.argsort(p4));sgn=(-1)**sum(pi[a]>pi[b]for a in range(3)for b in range(a+1,3))
  maps[target]=(j,inv,sgn)
assert len(maps)==12
intervals=[(0.,4.,35),(4.,8.5,17),(8.5,20.,21)]
nodes=[];weights=[];err=0.
for a,b,n in intervals:
 x,w=leggauss(n);nodes.extend(a+(b-a)*(x+1)/2);weights.extend(w*(b-a)/2)
 zz=max(2,min(14,2*n/a if a else 14))
 loge=(2*n+1)*math.log(b-a)+2*n*math.log(zz)-a*zz+4*math.lgamma(n+1)-math.log(2*n+1)-3*math.lgamma(2*n+1)
 err+=math.exp(loge)



# Fα(x)= i exp(iπ Σx/N) Rα(x), with R real and AP in coordinate x.
# By parity Rα(-x)=-Rα(x). The two AP phase factors in cross-correlation cancel,
# leaving real accumulated Fourier coefficients; AP shifts must retain seam minus signs.

# Real response is spatial-reflection covariant in link-anchored coordinate x:
# j=mu: hat b(-x_j-1)=+hat b(x_j) (shifted even);
# j=sigma!=mu: hat b(-x_j)=+hat b(x_j) (ordinary even);
# j neither: hat b(-x_j)=-hat b(x_j) (ordinary odd).
M=N//2

regions=[];acc=[]
for sig,mu in rep:
 inds=[]
 for ax in range(3):
  if ax==mu:inds.append(np.arange(M))
  elif ax==sig:inds.append(np.arange(M+1))
  else:inds.append(np.arange(1,M))
 # even d: time symmetry about d/2 if μ spatial, (d−1)/2 if μ temporal.
 tt=np.arange(M) if mu==3 else (np.arange(1,M) if sig==3 else np.arange(M+1))
 regions.append([inds+[tt+int(r)//2] for r in seps])
 acc.append(np.zeros((len(seps),)+tuple(len(x)for x in regions[-1][0]),float))
def region_get(Q,alpha,inds,mu=None,dt=0):
 shifts=np.zeros(4,dtype=int);shifts[3]=dt
 if mu is not None:shifts[mu]+=1
 ix=[];signs=[]
 for ax in range(4):
  raw=inds[ax]+shifts[ax];x=raw%N;mirror=np.minimum(x,N-x)
  sg=(-1.0)**np.floor_divide(raw,N)
  if ax==alpha:
   ii=np.clip(mirror-1,0,M-1);sg=sg*(x!=0)
  else:
   ii=np.clip(mirror,0,M-1);sg=sg*np.where(x>M,-1.,1.)*(x!=M)
  ix.append(ii)
  sh=[1]*4;sh[ax]=len(sg);signs.append(sg.reshape(sh))
 out=Q.swapaxes(0,alpha)[np.ix_(*ix)]
 for sg in signs:out*=sg
 return out
def expand_hat(field,sig,mu):
 ix=[];signs=[];x=np.arange(N)
 for ax in range(3):
  if ax==mu:ii=np.minimum(x,N-1-x);sg=np.ones(N)
  elif ax==sig:ii=np.minimum(x,N-x);sg=np.ones(N)
  else:ii=np.clip(np.minimum(x,N-x)-1,0,M-2);sg=np.where(x>M,-1.,1.)*(x!=0)*(x!=M)
  ix.append(ii);sh=[1]*4;sh[ax]=N;signs.append(sg.reshape(sh))
 ix.append(x)
 out=field[np.ix_(*ix)]
 for sg in signs:out*=sg
 return out
t0=time.time()
for iz,(t,w) in enumerate(zip(nodes,weights)):
 Q=QDCT(t)

 for k,(sig,mu,a,b) in enumerate(pairs):
  for j,r in enumerate(seps):
   inds=regions[k][j]
   Ra=region_get(Q,a,inds);Rb=region_get(Q,b,inds)
   Rma=region_get(Q,a,inds,mu=mu);Rmb=region_get(Q,b,inds,mu=mu)
   X=Ra*region_get(Q,b,inds,mu=mu,dt=-int(r))-Rb*region_get(Q,a,inds,mu=mu,dt=-int(r))
   Y=Rma*region_get(Q,b,inds,dt=-int(r))-Rmb*region_get(Q,a,inds,dt=-int(r))
   acc[k][j]+=w*eps[a,mu,b,sig]*(X+Y)/(2*V)
 if iz in [0,17,35,53,len(nodes)-1]:print("progress",N,iz+1,"/",len(nodes),"sec",time.time()-t0,flush=True)
del Q,Ra,Rb,Rma,Rmb,X,Y

print("DCT half-cube and spatial region accumulation",sum(a.size for a in acc),"vs",len(seps)*3*V,flush=True)

# Reduced real-to-complex transform directly on spatial parity region.
# Spatial ordinary-even DCT-I, odd DST-I (phase -i), shifted-even DCT-II (phase e^{iπkμ/N}).
# Then temporal rFFT; conjugate and divide V gives b on positive four-dimensional octant.
half=M+1;kk=np.arange(half);w1=1-np.exp(2j*np.pi*kk/N);lam1=abs(w1)**2
kw=np.ones(half);kw[1:-1]=2.
weight=kw[:,None,None,None]*kw[None,:,None,None]*kw[None,None,:,None]*kw[None,None,None,:]
lam=lam1[:,None,None,None]+lam1[None,:,None,None]+lam1[None,None,:,None]+lam1[None,None,None,:]
invla=np.divide(1.,lam,out=np.zeros_like(lam),where=lam>1e-12);del lam

def transform_region(field,sig,mu,d):
 Q=field.copy();odd=0
 for ax in range(3):
  if ax==mu:Q=spfft.dct(Q,type=2,axis=ax,workers=2,overwrite_x=True)
  elif ax==sig:Q=spfft.dct(Q,type=1,axis=ax,workers=2,overwrite_x=True)
  else:Q=spfft.dst(Q,type=1,axis=ax,workers=2,overwrite_x=True);odd+=1
 if mu==3:
  Q=spfft.dst(Q,type=2,axis=3,workers=2,overwrite_x=True);odd+=1
  center=(d-1)/2;kt=np.arange(1,half)
 elif sig==3:
  Q=spfft.dst(Q,type=1,axis=3,workers=2,overwrite_x=True);odd+=1
  center=d/2;kt=np.arange(1,M)
 else:
  Q=spfft.dct(Q,type=1,axis=3,workers=2,overwrite_x=True)
  center=d/2;kt=np.arange(half)
 out=Q.astype(complex);out*=((1j)**odd)/V
 out*=np.exp(2j*np.pi*kt*center/N).reshape(1,1,1,-1)
 if mu<3:
  sh=[1]*4;sh[mu]=M
  out*=np.exp(-1j*np.pi*np.arange(M)/N).reshape(sh)
 for ax in range(3):
  if ax==sig:continue
  zs=list(out.shape);zs[ax]=1;z=np.zeros(zs,dtype=complex)
  if ax==mu:out=np.concatenate((out,z),axis=ax)
  else:out=np.concatenate((z,out,z),axis=ax)
 if mu==3:
  zs=list(out.shape);zs[3]=1;out=np.concatenate((np.zeros(zs,dtype=complex),out),axis=3)
 elif sig==3:
  zs=list(out.shape);zs[3]=1;z=np.zeros(zs,dtype=complex);out=np.concatenate((z,out,z),axis=3)
 assert out.shape==(half,)*4
 return out
def sample_reduced(reps,sig,mu,k0):
 j,inv,sgn=maps[(sig,mu)];k=np.asarray(k0).copy();conj=False
 if k[3]>M:k=(-k)%N;conj=True
 # b(Tk)=detT sσ sμ e^{-ik'_μ δ} b(k) for reflected μ anchor.
 # To lift from positive k, each reflected spatial coordinate j gives - sign unless j==σ or μ.
 fac=sgn+0j
 for ax in range(3):
  if k[ax]>M:
   if ax==mu:fac*=np.exp(-2j*np.pi*k[ax]/N)
   elif ax!=sig:fac*=-1
   k[ax]=N-k[ax]
 val=fac*reps[j].transpose(inv)[tuple(k)]
 return val.conj()if conj else val
norm=np.zeros(len(seps));maxre=maxtr=maxdirect=0.
def direct_chunked(k0,r,testpairs,chunk=131072):
 kval=2*np.pi*np.asarray(k0)/N;sums=np.zeros(len(testpairs),complex)
 for start in range(0,V,chunk):
  stop=min(V,start+chunk);qind=np.stack(np.unravel_index(np.arange(start,stop),shape),axis=1)
  q=(2*qind+1)*(np.pi/N);p=q+kval
  sq=np.sin(q);sp=np.sin(p);Bq=3-np.sum(np.cos(q),axis=1);Bp=3-np.sum(np.cos(p),axis=1)
  eq=np.sqrt(Bq*Bq+np.sum(sq*sq,axis=1));ep=np.sqrt(Bp*Bp+np.sum(sp*sp,axis=1))
  den=(eq+ep)*(eq+Bq)*(ep+Bp);phase=np.exp(-1j*q[:,3]*r)/V
  for j,(sig,mu) in enumerate(testpairs):
   a,beta=[a for a in range(4)if a not in(sig,mu)]
   vb=(np.exp(1j*q[:,mu])+np.exp(-1j*p[:,mu]))/2
   sums[j]+=np.sum(phase*eps[a,mu,beta,sig]*(sp[:,a]*sq[:,beta]-sp[:,beta]*sq[:,a])*vb/den)
 return sums

for j,r in enumerate(seps):
 reps=[transform_region(acc[n][j],sig,mu,int(r))for n,(sig,mu)in enumerate(rep)]
 totalnorm=sum(mult*np.sum(abs(reps[k])**2*invla*weight)for k,mult in enumerate([6,3,3]))
 correction=0.
 for sig in range(4):
  tr=np.zeros((half,)*4,complex)
  for mu in range(4):
   if mu==sig:continue
   n,inv,sgn=maps[(sig,mu)];sh=[1]*4;sh[mu]=half
   tr+=sgn*reps[n].transpose(inv)*w1.reshape(sh)
  maxtr=max(maxtr,np.max(abs(tr)));correction+=np.sum(abs(tr)**2*invla**2*weight);del tr
 norm[j]=192/V*(totalnorm-correction)
 rng=np.random.default_rng(147+N)
 ks=np.vstack((rng.integers(0,N,size=(2,4)),np.eye(4,dtype=int)[:1],np.ones((1,4),int)*N//2))
 for i,k0 in enumerate(ks):
  testpairs=rep if i%2==0 else [(2,0),(1,3),(3,2)]
  vals=direct_chunked(k0,r,testpairs)
  for exact,(sig,mu) in zip(vals,testpairs):
   val=sample_reduced(reps,sig,mu,k0);minus=sample_reduced(reps,sig,mu,(-k0)%N)
   maxdirect=max(maxdirect,abs(exact-val));maxre=max(maxre,abs(minus-val.conj()))
 print("completed r",int(r),"normal",norm[j],"reality sample",maxre,"transverse",maxtr,"sample",maxdirect,"sec",time.time()-t0,flush=True)
 del reps
# Free P and L via spatial slices only.
p=(2*np.arange(N)+1)*np.pi/N;c=np.cos(p);s=np.sin(p)
cs=c[:,None,None]+c[None,:,None]+c[None,None,:]
ss=s[:,None,None]**2+s[None,:,None]**2+s[None,None,:]**2
c12=c[:,None,None]*c[None,:,None]
P03=np.zeros(len(seps));L=np.zeros(len(seps))
for i in range(N):
 BB=3-cs-c[i];oo=np.sqrt(BB*BB+ss+s[i]**2);hh=oo+BB
 P03-=s[i]*np.sin(seps*p[i])*np.sum(1/hh)/V
 L+=s[i]*np.sin(seps*p[i])*np.sum(c12/(oo*hh*hh))/V
M0=3*P03**2;harm=48*L*L/V;ratio=(norm+harm)/(4*M0);Pcont=1/(np.pi**2*seps.astype(float)**3)
print("FINAL N",N,"seps",seps,"P03",P03,"P03/infinite leading",-P03/Pcont,"M0",M0,flush=True)
print("norm",norm,"harm",harm,"L",L,"total",norm+harm,"ratio beta(1-R)",ratio,"ratio per g²",ratio/4,flush=True)
print("norm*r^6",norm*seps.astype(float)**6,"norm coeff divided log",norm*seps.astype(float)**6/np.log(seps),"harm frac",harm/(norm+harm),flush=True)
print("checks reality",maxre,"transverse",maxtr,"direct reconstructed sample residual",maxdirect,"Gauss bound",err,"tail",math.exp(-40)/2,"sec",time.time()-t0,flush=True)

```

## N64 additional diagnostics and N80 checkpoint
N64 denominator-corrected ordinary ratio χ²·β(1−R)_normal=(π⁴/12)Cnorm d⁶=[1.39052371681696,1.5414880234336055,2.026084930727246], log difference slopes [.5247609116899318,1.1951630303152165] for d12→16 and16→24, vs analytic6/π²=.6079271. Cnorm d⁶−(72/π⁶)ln d=[−.014797598034195197,−.017745013519590597,+.011587404227997256]. Earlier d12/16 negative finite residual roughly constant; d24 positive at d/N=.375 likely significant period effect. No fit.
N80 session64728 all 73 quadrature nodes finished in236.68s, region accumulator29,945,760 vs245,760,000 coefficients, octant finalization/direct streamed checks pending at this checkpoint. No scalar total reported yet. 

## N80 partial and direct sample acceleration
N80 r12 completed normal5.7319377988138865e−8 (vs N64 5.7368392335232665e−8, −0.0854%), sample b residual1.13483e−19, transverse3.59225e−20, sample reality0, elapsed385.45s including quadrature236.68s. r16 final direct checks pending, session64728. No final two-r total yet.
For next N96 even temporal midpoint code, shared exact direct samples across all requested r: construct 1D AP sin/cos/phase lookup tables, chunk q flat indices, compute p=q+k via modular index, reuse denominator and wedge across all separation phases in same block. This removes repeated full trig generation and per-r direct-sum loop. Validate N12 even d2/4/6: identical normal sums, sample5.54e−19, transverse6.51e−19, reality4.79e−21. Recommended standalone code for N96+ (even d):
```python

import numpy as np,itertools,os,math,time
from numpy.polynomial.legendre import leggauss
from scipy import fft as spfft
np.set_printoptions(precision=16)
N=int(os.getenv("N","32"));shape=(N,)*4;V=N**4
seps=np.array([int(x)for x in os.getenv("SEPS","8,12,16").split(",")]);assert np.all((seps>0)&(seps<=N//2)&(seps%2==0))
M=N//2
# positive AP momentum cube, signs reflected in physical coordinate transforms.
qp=(2*np.arange(M)+1)*np.pi/N
cs=np.cos(qp);sn=np.sin(qp)
BB=3-cs[:,None,None,None]-cs[None,:,None,None]-cs[None,None,:,None]-cs[None,None,None,:]
oo=np.sqrt(BB*BB+sn[:,None,None,None]**2+sn[None,:,None,None]**2+sn[None,None,:,None]**2+sn[None,None,None,:]**2)
fhalf=sn[:,None,None,None]/(oo+BB)
def QDCT(t):
 Q=fhalf*np.exp(-t*oo)
 R=spfft.dst(Q,type=2,axis=0,workers=2)
 for ax in (1,2,3):R=spfft.dct(R,type=2,axis=ax,workers=2,overwrite_x=True)
 return -R
eps=np.zeros((4,4,4,4))
for ids in itertools.permutations(range(4)):eps[ids]=(-1)**sum(ids[i]>ids[j]for i in range(4)for j in range(i+1,4))
# Representatives under spatial permutations (σ,μ), multiplicity6,3,3.
rep=[(0,1),(3,0),(0,3)]
pairs=[(sig,mu,*[j for j in range(4)if j not in(sig,mu)])for sig,mu in rep]
# Positive spatial permutations preserve time separation, axial pseudovector det parity.
maps={}
for j,(sig,mu) in enumerate(rep):
 for pi in itertools.permutations(range(3)):
  p4=pi+(3,);target=(p4[sig],p4[mu]);inv=tuple(np.argsort(p4));sgn=(-1)**sum(pi[a]>pi[b]for a in range(3)for b in range(a+1,3))
  maps[target]=(j,inv,sgn)
assert len(maps)==12
intervals=[(0.,4.,35),(4.,8.5,17),(8.5,20.,21)]
nodes=[];weights=[];err=0.
for a,b,n in intervals:
 x,w=leggauss(n);nodes.extend(a+(b-a)*(x+1)/2);weights.extend(w*(b-a)/2)
 zz=max(2,min(14,2*n/a if a else 14))
 loge=(2*n+1)*math.log(b-a)+2*n*math.log(zz)-a*zz+4*math.lgamma(n+1)-math.log(2*n+1)-3*math.lgamma(2*n+1)
 err+=math.exp(loge)



# Fα(x)= i exp(iπ Σx/N) Rα(x), with R real and AP in coordinate x.
# By parity Rα(-x)=-Rα(x). The two AP phase factors in cross-correlation cancel,
# leaving real accumulated Fourier coefficients; AP shifts must retain seam minus signs.

# Real response is spatial-reflection covariant in link-anchored coordinate x:
# j=mu: hat b(-x_j-1)=+hat b(x_j) (shifted even);
# j=sigma!=mu: hat b(-x_j)=+hat b(x_j) (ordinary even);
# j neither: hat b(-x_j)=-hat b(x_j) (ordinary odd).
M=N//2

regions=[];acc=[]
for sig,mu in rep:
 inds=[]
 for ax in range(3):
  if ax==mu:inds.append(np.arange(M))
  elif ax==sig:inds.append(np.arange(M+1))
  else:inds.append(np.arange(1,M))
 # even d: time symmetry about d/2 if μ spatial, (d−1)/2 if μ temporal.
 tt=np.arange(M) if mu==3 else (np.arange(1,M) if sig==3 else np.arange(M+1))
 regions.append([inds+[tt+int(r)//2] for r in seps])
 acc.append(np.zeros((len(seps),)+tuple(len(x)for x in regions[-1][0]),float))
def region_get(Q,alpha,inds,mu=None,dt=0):
 shifts=np.zeros(4,dtype=int);shifts[3]=dt
 if mu is not None:shifts[mu]+=1
 ix=[];signs=[]
 for ax in range(4):
  raw=inds[ax]+shifts[ax];x=raw%N;mirror=np.minimum(x,N-x)
  sg=(-1.0)**np.floor_divide(raw,N)
  if ax==alpha:
   ii=np.clip(mirror-1,0,M-1);sg=sg*(x!=0)
  else:
   ii=np.clip(mirror,0,M-1);sg=sg*np.where(x>M,-1.,1.)*(x!=M)
  ix.append(ii)
  sh=[1]*4;sh[ax]=len(sg);signs.append(sg.reshape(sh))
 out=Q.swapaxes(0,alpha)[np.ix_(*ix)]
 for sg in signs:out*=sg
 return out
def expand_hat(field,sig,mu):
 ix=[];signs=[];x=np.arange(N)
 for ax in range(3):
  if ax==mu:ii=np.minimum(x,N-1-x);sg=np.ones(N)
  elif ax==sig:ii=np.minimum(x,N-x);sg=np.ones(N)
  else:ii=np.clip(np.minimum(x,N-x)-1,0,M-2);sg=np.where(x>M,-1.,1.)*(x!=0)*(x!=M)
  ix.append(ii);sh=[1]*4;sh[ax]=N;signs.append(sg.reshape(sh))
 ix.append(x)
 out=field[np.ix_(*ix)]
 for sg in signs:out*=sg
 return out
t0=time.time()
for iz,(t,w) in enumerate(zip(nodes,weights)):
 Q=QDCT(t)

 for k,(sig,mu,a,b) in enumerate(pairs):
  for j,r in enumerate(seps):
   inds=regions[k][j]
   Ra=region_get(Q,a,inds);Rb=region_get(Q,b,inds)
   Rma=region_get(Q,a,inds,mu=mu);Rmb=region_get(Q,b,inds,mu=mu)
   X=Ra*region_get(Q,b,inds,mu=mu,dt=-int(r))-Rb*region_get(Q,a,inds,mu=mu,dt=-int(r))
   Y=Rma*region_get(Q,b,inds,dt=-int(r))-Rmb*region_get(Q,a,inds,dt=-int(r))
   acc[k][j]+=w*eps[a,mu,b,sig]*(X+Y)/(2*V)
 if iz in [0,17,35,53,len(nodes)-1]:print("progress",N,iz+1,"/",len(nodes),"sec",time.time()-t0,flush=True)
del Q,Ra,Rb,Rma,Rmb,X,Y

print("DCT half-cube and spatial region accumulation",sum(a.size for a in acc),"vs",len(seps)*3*V,flush=True)

# Reduced real-to-complex transform directly on spatial parity region.
# Spatial ordinary-even DCT-I, odd DST-I (phase -i), shifted-even DCT-II (phase e^{iπkμ/N}).
# Then temporal rFFT; conjugate and divide V gives b on positive four-dimensional octant.
half=M+1;kk=np.arange(half);w1=1-np.exp(2j*np.pi*kk/N);lam1=abs(w1)**2
kw=np.ones(half);kw[1:-1]=2.
weight=kw[:,None,None,None]*kw[None,:,None,None]*kw[None,None,:,None]*kw[None,None,None,:]
lam=lam1[:,None,None,None]+lam1[None,:,None,None]+lam1[None,None,:,None]+lam1[None,None,None,:]
invla=np.divide(1.,lam,out=np.zeros_like(lam),where=lam>1e-12);del lam

def transform_region(field,sig,mu,d):
 Q=field.copy();odd=0
 for ax in range(3):
  if ax==mu:Q=spfft.dct(Q,type=2,axis=ax,workers=2,overwrite_x=True)
  elif ax==sig:Q=spfft.dct(Q,type=1,axis=ax,workers=2,overwrite_x=True)
  else:Q=spfft.dst(Q,type=1,axis=ax,workers=2,overwrite_x=True);odd+=1
 if mu==3:
  Q=spfft.dst(Q,type=2,axis=3,workers=2,overwrite_x=True);odd+=1
  center=(d-1)/2;kt=np.arange(1,half)
 elif sig==3:
  Q=spfft.dst(Q,type=1,axis=3,workers=2,overwrite_x=True);odd+=1
  center=d/2;kt=np.arange(1,M)
 else:
  Q=spfft.dct(Q,type=1,axis=3,workers=2,overwrite_x=True)
  center=d/2;kt=np.arange(half)
 out=Q.astype(complex);out*=((1j)**odd)/V
 out*=np.exp(2j*np.pi*kt*center/N).reshape(1,1,1,-1)
 if mu<3:
  sh=[1]*4;sh[mu]=M
  out*=np.exp(-1j*np.pi*np.arange(M)/N).reshape(sh)
 for ax in range(3):
  if ax==sig:continue
  zs=list(out.shape);zs[ax]=1;z=np.zeros(zs,dtype=complex)
  if ax==mu:out=np.concatenate((out,z),axis=ax)
  else:out=np.concatenate((z,out,z),axis=ax)
 if mu==3:
  zs=list(out.shape);zs[3]=1;out=np.concatenate((np.zeros(zs,dtype=complex),out),axis=3)
 elif sig==3:
  zs=list(out.shape);zs[3]=1;z=np.zeros(zs,dtype=complex);out=np.concatenate((z,out,z),axis=3)
 assert out.shape==(half,)*4
 return out
def sample_reduced(reps,sig,mu,k0):
 j,inv,sgn=maps[(sig,mu)];k=np.asarray(k0).copy();conj=False
 if k[3]>M:k=(-k)%N;conj=True
 # b(Tk)=detT sσ sμ e^{-ik'_μ δ} b(k) for reflected μ anchor.
 # To lift from positive k, each reflected spatial coordinate j gives - sign unless j==σ or μ.
 fac=sgn+0j
 for ax in range(3):
  if k[ax]>M:
   if ax==mu:fac*=np.exp(-2j*np.pi*k[ax]/N)
   elif ax!=sig:fac*=-1
   k[ax]=N-k[ax]
 val=fac*reps[j].transpose(inv)[tuple(k)]
 return val.conj()if conj else val
norm=np.zeros(len(seps));maxre=maxtr=maxdirect=0.

# Shared exact direct sample checks across all separations; only 1D AP trig lookup.
pp1=(2*np.arange(N)+1)*np.pi/N;sin1=np.sin(pp1);cos1=np.cos(pp1);ep1=np.exp(1j*pp1)
phase1=np.exp(-1j*pp1[:,None]*seps)/V
def direct_chunked_multi(k0,testpairs,chunk=262144):
 k0=np.asarray(k0);sums=np.zeros((len(seps),len(testpairs)),complex)
 for start in range(0,V,chunk):
  stop=min(V,start+chunk);qind=np.stack(np.unravel_index(np.arange(start,stop),shape),axis=1);pind=(qind+k0)%N
  sq=sin1[qind];sp=sin1[pind];Bq=3-np.sum(cos1[qind],axis=1);Bp=3-np.sum(cos1[pind],axis=1)
  eq=np.sqrt(Bq*Bq+np.sum(sq*sq,axis=1));ep=np.sqrt(Bp*Bp+np.sum(sp*sp,axis=1))
  den=(eq+ep)*(eq+Bq)*(ep+Bp);phase=phase1[qind[:,3]]
  for j,(sig,mu) in enumerate(testpairs):
   a,beta=[a for a in range(4)if a not in(sig,mu)]
   vb=(ep1[qind[:,mu]]+ep1[pind[:,mu]].conj())/2
   val=eps[a,mu,beta,sig]*(sp[:,a]*sq[:,beta]-sp[:,beta]*sq[:,a])*vb/den
   sums[:,j]+=phase.T@val
 return sums
rng=np.random.default_rng(147+N)
ks=np.vstack((rng.integers(0,N,size=(1 if N>=80 else 2,4)),np.eye(4,dtype=int)[:1],np.ones((1,4),int)*N//2))
directdata=[]
for i,k0 in enumerate(ks):
 testpairs=rep if i%2==0 else [(2,0),(1,3),(3,2)]
 vals=direct_chunked_multi(k0,testpairs)
 directdata.append((k0,testpairs,vals))
 print("direct sample computed",tuple(k0),"sec",time.time()-t0,flush=True)
for j,r in enumerate(seps):
 reps=[transform_region(acc[n][j],sig,mu,int(r))for n,(sig,mu)in enumerate(rep)]
 totalnorm=sum(mult*np.sum(abs(reps[k])**2*invla*weight)for k,mult in enumerate([6,3,3]))
 correction=0.
 for sig in range(4):
  tr=np.zeros((half,)*4,complex)
  for mu in range(4):
   if mu==sig:continue
   n,inv,sgn=maps[(sig,mu)];sh=[1]*4;sh[mu]=half
   tr+=sgn*reps[n].transpose(inv)*w1.reshape(sh)
  maxtr=max(maxtr,np.max(abs(tr)));correction+=np.sum(abs(tr)**2*invla**2*weight);del tr
 norm[j]=192/V*(totalnorm-correction)

 for k0,testpairs,vals in directdata:
  for exact,(sig,mu) in zip(vals[j],testpairs):
   val=sample_reduced(reps,sig,mu,k0);minus=sample_reduced(reps,sig,mu,(-k0)%N)
   maxdirect=max(maxdirect,abs(exact-val));maxre=max(maxre,abs(minus-val.conj()))
 print("completed r",int(r),"normal",norm[j],"reality sample",maxre,"transverse",maxtr,"sample",maxdirect,"sec",time.time()-t0,flush=True)
 del reps
# Free P and L via spatial slices only.
p=(2*np.arange(N)+1)*np.pi/N;c=np.cos(p);s=np.sin(p)
cs=c[:,None,None]+c[None,:,None]+c[None,None,:]
ss=s[:,None,None]**2+s[None,:,None]**2+s[None,None,:]**2
c12=c[:,None,None]*c[None,:,None]
P03=np.zeros(len(seps));L=np.zeros(len(seps))
for i in range(N):
 BB=3-cs-c[i];oo=np.sqrt(BB*BB+ss+s[i]**2);hh=oo+BB
 P03-=s[i]*np.sin(seps*p[i])*np.sum(1/hh)/V
 L+=s[i]*np.sin(seps*p[i])*np.sum(c12/(oo*hh*hh))/V
M0=3*P03**2;harm=48*L*L/V;ratio=(norm+harm)/(4*M0);Pcont=1/(np.pi**2*seps.astype(float)**3)
print("FINAL N",N,"seps",seps,"P03",P03,"P03/infinite leading",-P03/Pcont,"M0",M0,flush=True)
print("norm",norm,"harm",harm,"L",L,"total",norm+harm,"ratio beta(1-R)",ratio,"ratio per g²",ratio/4,flush=True)
print("norm*r^6",norm*seps.astype(float)**6,"norm coeff divided log",norm*seps.astype(float)**6/np.log(seps),"harm frac",harm/(norm+harm),flush=True)
print("checks reality",maxre,"transverse",maxtr,"direct reconstructed sample residual",maxdirect,"Gauss bound",err,"tail",math.exp(-40)/2,"sec",time.time()-t0,flush=True)

```

## N80 FULL final r12/16 (no OOM)
Cnorm [5.7319377988138865e−8,1.1233408950393517e−8], Ch [1.943863134675496e−11,1.064148801029368e−11], total βΔ [5.7338816619485622e−8,1.1244050438403811e−8]. P03 [−6.342426201557587e−5,−2.5829551628307715e−5], χ [1.0816802649068062,1.044182861532818], M0 [1.2067911036661259e−8,2.0014972119582413e−9]. β(1−R) [1.1878364127249386,1.4044549214488744], per g² [0.2969591031812346,0.3511137303622186]. Cnorm d⁶ [.1711547455625348,.1884653283770853], normalized log [.0688777365448062,.0679744986572828]. L [.0040727916817049,.0030134260295303], harm fractions [.03390135%,.09464106%]. Reality sample0, transverse3.5922462772078405e−20, direct reconstructed sample1.134832716484577e−19. Gauss analytic bound1.951374605222921e−19 plus tail2.1241771276457944e−18. Quadrature236.68s, total546.92s, expensive per-r direct streaming dominated later. N64→80 ratio changes +.059% r12, +.270% r16; normal decreases .0854%,.755%. Both fixed separations quite stable compared to lower N, no continuum extrapolation. N80 session64728 completed. N96 r16/24 temporal midpoint + octant + shared exact direct sample implementation session78955 launched sequentially, no parallel large jobs.

## N96 checkpoint (ongoing)
N96 r16/24 actual temporal-midpoint octant run session78955, exact code in final section above. Last observed18/73 quadrature at129.70s, active, no scalar yet. No parallel large tasks. Free denominator χ96 d16/24 independently checked [1.042801253180403,1.025962606177428]; near fixed-r volume stabilization expected for d16, not inferred for coefficient. N80 denominator-corrected ordinary ratio [1.3893356826168728,1.5298530273863884] at r12/16, log difference slope .48844665074869453 vs analytic asymptotic6/π²; Cnorm d⁶−(72/π⁶)ln d residual [−.014943954090387818,−.019178349475039214]. This is finite lattice diagnostic, not a physical extrapolation.

## N96 FULL r16/24 (temporal midpoint, all-axis trigonometric transforms, shared direct checks)
Cnorm [1.121692796755731e−8,1.133637779110238e−9], Ch [5.2525893235462341e−12,2.2213028393262628e−12], βΔ total [1.1222180556880857e−8,1.1358590819495643e−9]. P03 [−2.5795375311511625e−5,−7.5196575253670873e−6], χ [1.0428012531804034,1.0259626061774276], M0 [1.9962041623852304e−9,1.6963574789642962e−10]. β(1−R) [1.405439980581904,1.6739677456473652], per g² [.351359995145476,.4184919364118413]. Cnorm d⁶ [.18818882336815,.2166415532939971], log quotient [.0678747705559898,.0681679936397674]. L [.0030486570380274,.0019825572318872], harm fractions [.04680543%,.19556148%]. 
Quadrature450.47s, region accumulator31,191,456 vs509,607,936 coefficients. Three shared exact direct momentum checks computed at k=(86,45,62,84), (1,0,0,0), (48,48,48,48), both separations simultaneously with AP trig lookup chunks. Sample reality0, full octant transverse2.7740329663605437e−20, direct reconstructed sample max2.572871421285354e−19. Analytic Gauss bound1.951374605222921e−19, tail2.1241771276457944e−18, float validated separately. Total597.94s, no OOM, session78955 completed.
N80→96 fixed r16 ratio +0.0701%; N64→96 r24 ratio +3.05%. Denominator corrected ordinary Cnorm*d⁶·π⁴/12=[1.527608518920827,1.7585713988802205], log slope 0.5696245505242851 (theoretical .607927). Infinite-volume subleading constant independently derived and evaluated ~−.0282708272 in np-neutral-infinite-volume-log-constant-dec27.md; N96 finite residual Cnorm d⁶−(72/π⁶)ln d=[-0.01945485448397452,-0.02136806582195666], not asserted convergent at fixed fraction d/N. All requested large-volume runs complete; no hidden running jobs. 

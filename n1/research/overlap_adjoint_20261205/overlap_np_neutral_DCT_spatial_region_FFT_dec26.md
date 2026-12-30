# Further exact finite parity reductions: AP DCT/DST and spatial region accumulation
Research-only acceleration of explicit finite Gaussian coefficient, no physical extrapolation. Based on np-neutral-FFT-reduced-N32-40-48-dec27.md and exact closed vertex.
   
## Half AP cube transform
For even N=2M, AP p_j=(2n+1)π/N; positive half n=0..M−1, p∈(0,π). f0(p,t)=sin p0/h exp(−tω) odd p0 and even other axes. Physical coordinate transform F0 tilde = Σ e^(−ipx)f0 = −16 i Σ_positive f0 sin(p0 x0) Π_{j>0}cos(p_j x_j). Thus R0=Im F0tilde is exactly negative composition of DST-II along axis0 (outputs x0=1..M) and DCT-II along other axes (x_j=0..M−1); each SciPy typeII transform contributes factor2. Fill x0=0 with zero; extend odd axis0 under AP wrap with positive mirror x→N−x, even axes with zero at x=M and negative mirror. Other Rα are coordinate swaps of R0. Transform only N⁴/16 real values, no complex 4D FFT each quadrature and no discarded imaginary rounding.
   
## Spatial coordinate region for real hat b
The link-anchored Fourier coefficient bσμ(k;r) transforms under reflection j∈{spatial axes} with axial pseudovector sign det(T)sσ and oriented link sign sμ, link anchor phase exp(−ik'_μ δ_{jμ}), k'=Tk. Therefore its gauge Fourier transform hat bσμ(x) obeys: 
- j=μ spatial: hat b(−x_j−1)=+hat b(x_j), even about link midpoint −1/2.
- j=σ spatial: ordinary even about0.
- j neither: ordinary odd about0.
Time coordinate untouched (separation temporal). For each of three representative ordered spin pairs, accumulate the exact real AP-R product formula only on region indices: j=μ x=0..M−1, j=σ x=0..M, j neither x=1..M−1, time full N. Extract AP shifted coordinates with modular index and (-1)^wrap, not naive periodic roll. Restore all omitted spatial entries by stated symmetry before final IFFT. This cuts accumulator by about8 (N12 19260 entries vs186624; endpoints further reduce). 
N12 full numerical regression using 73-node split Gauss: normal [9.2200425985885175e−5,4.1027726840919082e−5,1.6842818769253686e−5] identical to earlier direct/FFT, reconstructed b direct sampled residual3.47e−18, full reality exactly0, transverse4.45e−18. Analytic reciprocal quadrature bound1.9513746052e−19 + tail2.1241771276e−18; floating error separately checked. Code ready for larger-volume next wake. 
   
## Standalone code
```python

import numpy as np,itertools,os,math,time
from numpy.polynomial.legendre import leggauss
from scipy import fft as spfft
np.set_printoptions(precision=16)
N=int(os.getenv("N","32"));shape=(N,)*4;V=N**4
seps=np.array([int(x)for x in os.getenv("SEPS","8,12,16").split(",")]);assert np.all((seps>0)&(seps<=N//2))
coords=np.stack(np.indices(shape,dtype=np.int32),axis=-1).reshape(V,4)
ap=(2*coords+1)*(np.pi/N);si=np.sin(ap);B=3-np.sum(np.cos(ap),axis=1);omega=np.sqrt(B*B+np.sum(si*si,axis=1));h=omega+B
assert omega.min()>1-1e-12 and omega.max()<7+1e-12
M=N//2
# positive AP momentum cube, signs reflected in physical coordinate transforms.
qp=(2*np.arange(M)+1)*np.pi/N
cs=np.cos(qp);sn=np.sin(qp)
BB=3-cs[:,None,None,None]-cs[None,:,None,None]-cs[None,None,:,None]-cs[None,None,None,:]
oo=np.sqrt(BB*BB+sn[:,None,None,None]**2+sn[None,:,None,None]**2+sn[None,None,:,None]**2+sn[None,None,None,:]**2)
fhalf=sn[:,None,None,None]/(oo+BB)
def R0DCT(t):
 Q=fhalf*np.exp(-t*oo)
 R=spfft.dst(Q,type=2,axis=0,workers=2)
 for ax in (1,2,3):R=spfft.dct(R,type=2,axis=ax,workers=2,overwrite_x=True)
 R=-R
 # axis0 supported x=1..M, odd global Fourier sine -> mirrored positive after AP wrap
 rr0=np.zeros((1,)+R.shape[1:])
 R=np.concatenate((rr0,R,R[M-2::-1]),axis=0)
 # spatial axes supported x=0..M-1, even -> zero at M and negative mirrored values
 for ax in (1,2,3):
  zshape=list(R.shape);zshape[ax]=1
  sl=[slice(None)]*4;sl[ax]=slice(M-1,0,-1)
  R=np.concatenate((R,np.zeros(zshape),-R[tuple(sl)]),axis=ax)
 return R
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
neg=np.ravel_multi_index(((-coords)%N).T,shape)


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
def region_get(A,inds,mu=None,dt=0):
 shifts=np.zeros(4,dtype=int);shifts[3]=dt
 if mu is not None:shifts[mu]+=1
 ix=[];signs=[]
 for ax in range(4):
  raw=inds[ax]+shifts[ax];ix.append(raw%N)
  if shifts[ax]!=0:
   sg=(-1.0)**np.floor_divide(raw,N)
   sh=[1]*4;sh[ax]=len(sg);signs.append(sg.reshape(sh))
 out=A[np.ix_(*ix)]
 for sg in signs:out*=sg
 return out
def expand_hat(field,sig,mu):
 R=field
 for ax in range(3):
  if ax==mu:R=np.concatenate((R,np.flip(R,axis=ax)),axis=ax)
  elif ax==sig:
   sl=[slice(None)]*4;sl[ax]=slice(M-1,0,-1)
   R=np.concatenate((R,R[tuple(sl)]),axis=ax)
  else:
   zs=list(R.shape);zs[ax]=1;z=np.zeros(zs)
   R=np.concatenate((z,R,z,-np.flip(R,axis=ax)),axis=ax)
 return R
t0=time.time()
for iz,(t,w) in enumerate(zip(nodes,weights)):
 R0=R0DCT(t);R=[R0.swapaxes(0,a) for a in range(4)]
 for k,(sig,mu,a,b) in enumerate(pairs):
  inds=regions[k]
  Ra=region_get(R[a],inds);Rb=region_get(R[b],inds)
  Rma=region_get(R[a],inds,mu=mu);Rmb=region_get(R[b],inds,mu=mu)
  for j,r in enumerate(seps):
   X=Ra*region_get(R[b],inds,mu=mu,dt=-int(r))-Rb*region_get(R[a],inds,mu=mu,dt=-int(r))
   Y=Rma*region_get(R[b],inds,dt=-int(r))-Rmb*region_get(R[a],inds,dt=-int(r))
   acc[k][j]+=w*eps[a,mu,b,sig]*(X+Y)/(2*V)
 if iz in [0,17,35,53,len(nodes)-1]:print("progress",N,iz+1,"/",len(nodes),"sec",time.time()-t0,flush=True)
del R0,R,Ra,Rb,Rma,Rmb,X,Y
print("DCT half-cube and spatial region accumulation",sum(a.size for a in acc),"vs",len(seps)*3*V,flush=True)
b=np.empty((len(seps),3,V),complex)
for j in range(len(seps)):
 for k,(sig,mu) in enumerate(rep):
  full=expand_hat(acc[k][j],sig,mu)
  assert full.shape==shape
  b[j,k]=spfft.ifftn(full,workers=2).reshape(V)
del acc,full
# periodic link covariance and transverse correction.
w=1-np.exp(2j*np.pi*coords/N);la=np.sum(abs(w)**2,axis=1);mask=la>1e-12
norm=np.zeros(len(seps));maxre=maxtr=maxdirect=maxorbit=0.
for j,r in enumerate(seps):
 reps=b[j];totalnorm=sum(mult*np.sum(abs(reps[k,mask])**2/la[mask])for k,mult in enumerate([6,3,3]))
 correction=0.
 for sig in range(4):
  tr=np.zeros(V,complex)
  for mu in range(4):
   if mu==sig:continue
   k,inv,sgn=maps[(sig,mu)]
   bt=sgn*reps[k].reshape(shape).transpose(inv).reshape(-1)
   tr+=bt*w[:,mu]
  maxtr=max(maxtr,np.max(abs(tr)));correction+=np.sum(abs(tr[mask])**2/la[mask]**2)
 norm[j]=192/V*(totalnorm-correction)
 maxre=max(maxre,np.max(abs(reps[:,neg]-reps.conj())))
 # direct exact samples on representative and random transformed components
 rng=np.random.default_rng(147+N)
 ks=np.vstack((rng.integers(0,N,size=(4 if N<=32 else 2,4)),np.eye(4,dtype=int)[:2],np.ones((1,4),int)*N//2))
 phase=np.exp(-1j*ap[:,3]*r)/V
 for i,k0 in enumerate(ks):
  shift=np.ravel_multi_index(((coords+k0)%N).T,shape);sp=si[shift];sq=si;den=(omega[shift]+omega)*h[shift]*h
  vb=(np.exp(1j*ap)+np.exp(-1j*(ap+2*np.pi*k0/N)))/2
  ir=np.ravel_multi_index(tuple(k0),shape)
  testpairs=rep if i%2==0 else [(2,0),(1,3),(3,2)]
  for sig,mu in testpairs:
   a,beta=[z for z in range(4)if z not in(sig,mu)]
   exact=np.sum(phase*eps[a,mu,beta,sig]*(sp[:,a]*sq[:,beta]-sp[:,beta]*sq[:,a])*vb[:,mu]/den)
   k,inv,sgn=maps[(sig,mu)];val=sgn*reps[k].reshape(shape).transpose(inv)[tuple(k0)]
   maxdirect=max(maxdirect,abs(exact-val))
P03=-np.mean(si[:,3,None]*np.sin(ap[:,3,None]*seps)/h[:,None],axis=0);M0=3*P03**2
L=np.mean(np.cos(ap[:,0,None])*np.cos(ap[:,1,None])*si[:,3,None]*np.sin(ap[:,3,None]*seps)/(omega*h*h)[:,None],axis=0)
harm=48*L*L/V;ratio=(norm+harm)/(4*M0)
Pcont=1/(np.pi**2*seps.astype(float)**3)
print("FINAL N",N,"seps",seps,"P03",P03,"P03/infinite leading",-P03/Pcont,"M0",M0,flush=True)
print("norm",norm,"harm",harm,"L",L,"total",norm+harm,"ratio beta(1-R)",ratio,"ratio per g²",ratio/4,flush=True)
print("norm*r^6",norm*seps.astype(float)**6,"norm coeff divided log",norm*seps.astype(float)**6/np.log(seps),"harm frac",harm/(norm+harm),flush=True)
print("checks reality",maxre,"transverse",maxtr,"direct reconstructed sample residual",maxdirect,"Gauss bound",err,"tail",math.exp(-40)/2,"sec",time.time()-t0,flush=True)

```

## Memory-lean finalization (needed at N48 and beyond)
Old N48 real-full accumulator completed all73 quadrature nodes but process OOM exit137 during final multi-separation inverse allocation. No result from that run. New spatial-region implementation removes all full AP p, sin, omega arrays during quadrature (half cube only), finalizes one separation at a time with three reconstructed spin reps, broadcasts periodic λ/d, streams direct closed-sum samples in chunks131072 AP momenta, and computes free P/L by spatial slices. N12 direct norms agree ≤1e−18, direct b sample5.76e−19, reality0, transverse2.06e−18, elapsed.75s. N48 retry session5536 now running this exact lean code.

Further half-spectrum finalization: since real hat b, b(k)=conj(rfftn(hat b))/V on temporal half k4=0..N/2. Sum weighted by2 interior temporal modes and1 at 0/Nyquist, λ symmetric and spatial permutations preserve time half. Transverse check on half implies by conjugation full, reality independently checked on self-conjugate temporal boundaries; random direct k sample reflected to −k and conjugated if beyond half. Halves final memory and FFT volume. N12 exact regression against direct sums: Cnorm [9.2200425985885284e−5,4.1027726840919122e−5,1.6842818769253696e−5], reality1.13e−18, transverse2.08e−18, direct sample5.61e−19, elapsed.43s. This is the recommended N64 onward implementation. Exact standalone code:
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
def R0DCT(t):
 Q=fhalf*np.exp(-t*oo)
 R=spfft.dst(Q,type=2,axis=0,workers=2)
 for ax in (1,2,3):R=spfft.dct(R,type=2,axis=ax,workers=2,overwrite_x=True)
 R=-R
 # axis0 supported x=1..M, odd global Fourier sine -> mirrored positive after AP wrap
 rr0=np.zeros((1,)+R.shape[1:])
 R=np.concatenate((rr0,R,R[M-2::-1]),axis=0)
 # spatial axes supported x=0..M-1, even -> zero at M and negative mirrored values
 for ax in (1,2,3):
  zshape=list(R.shape);zshape[ax]=1
  sl=[slice(None)]*4;sl[ax]=slice(M-1,0,-1)
  R=np.concatenate((R,np.zeros(zshape),-R[tuple(sl)]),axis=ax)
 return R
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
def region_get(A,inds,mu=None,dt=0):
 shifts=np.zeros(4,dtype=int);shifts[3]=dt
 if mu is not None:shifts[mu]+=1
 ix=[];signs=[]
 for ax in range(4):
  raw=inds[ax]+shifts[ax];ix.append(raw%N)
  if shifts[ax]!=0:
   sg=(-1.0)**np.floor_divide(raw,N)
   sh=[1]*4;sh[ax]=len(sg);signs.append(sg.reshape(sh))
 out=A[np.ix_(*ix)]
 for sg in signs:out*=sg
 return out
def expand_hat(field,sig,mu):
 R=field
 for ax in range(3):
  if ax==mu:R=np.concatenate((R,np.flip(R,axis=ax)),axis=ax)
  elif ax==sig:
   sl=[slice(None)]*4;sl[ax]=slice(M-1,0,-1)
   R=np.concatenate((R,R[tuple(sl)]),axis=ax)
  else:
   zs=list(R.shape);zs[ax]=1;z=np.zeros(zs)
   R=np.concatenate((z,R,z,-np.flip(R,axis=ax)),axis=ax)
 return R
t0=time.time()
for iz,(t,w) in enumerate(zip(nodes,weights)):
 R0=R0DCT(t);R=[R0.swapaxes(0,a) for a in range(4)]
 for k,(sig,mu,a,b) in enumerate(pairs):
  inds=regions[k]
  Ra=region_get(R[a],inds);Rb=region_get(R[b],inds)
  Rma=region_get(R[a],inds,mu=mu);Rmb=region_get(R[b],inds,mu=mu)
  for j,r in enumerate(seps):
   X=Ra*region_get(R[b],inds,mu=mu,dt=-int(r))-Rb*region_get(R[a],inds,mu=mu,dt=-int(r))
   Y=Rma*region_get(R[b],inds,dt=-int(r))-Rmb*region_get(R[a],inds,dt=-int(r))
   acc[k][j]+=w*eps[a,mu,b,sig]*(X+Y)/(2*V)
 if iz in [0,17,35,53,len(nodes)-1]:print("progress",N,iz+1,"/",len(nodes),"sec",time.time()-t0,flush=True)
del R0,R,Ra,Rb,Rma,Rmb,X,Y

print("DCT half-cube and spatial region accumulation",sum(a.size for a in acc),"vs",len(seps)*3*V,flush=True)
# Bounded-memory finalization: process one r and reconstruct one spin component at a time.
k1=2*np.pi*np.arange(N)/N;w1=1-np.exp(1j*k1);lam1=abs(w1)**2
half=N//2+1
lam=lam1[:,None,None,None]+lam1[None,:,None,None]+lam1[None,None,:,None]+lam1[None,None,None,:half]
kw=np.ones(half);kw[1:-1]=2.;kw=kw.reshape(1,1,1,half)
invla=np.divide(1.,lam,out=np.zeros_like(lam),where=lam>1e-12);del lam
norm=np.zeros(len(seps));maxre=maxtr=maxdirect=0.
def neg_reflect(A):
 out=A
 for ax in range(4):out=np.roll(np.flip(out,axis=ax),1,axis=ax)
 return out
# Direct sample closed coefficient using streaming AP q chunks. No full p coordinate array.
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
 reps=[]
 for n,(sig,mu) in enumerate(rep):
  full=expand_hat(acc[n][j],sig,mu);assert full.shape==shape
  reps.append(spfft.rfftn(full,workers=2).conj()/V);del full
 totalnorm=sum(mult*np.sum(abs(reps[k])**2*invla*kw)for k,mult in enumerate([6,3,3]))
 correction=0.
 for sig in range(4):
  tr=np.zeros(shape[:3]+(half,),complex)
  for mu in range(4):
   if mu==sig:continue
   n,inv,sgn=maps[(sig,mu)];sh=[1]*4;sh[mu]=half if mu==3 else N
   tr+=sgn*reps[n].transpose(inv)*(w1[:half] if mu==3 else w1).reshape(sh)
  maxtr=max(maxtr,np.max(abs(tr)));correction+=np.sum(abs(tr)**2*invla**2*kw);del tr
 norm[j]=192/V*(totalnorm-correction)
 for a in reps:
  for kt in (0,half-1):
   ar=a[:,:,:,kt];neg=ar
   for ax in range(3):neg=np.roll(np.flip(neg,axis=ax),1,axis=ax)
   maxre=max(maxre,np.max(abs(neg-ar.conj())))
 rng=np.random.default_rng(147+N)
 ks=np.vstack((rng.integers(0,N,size=(2,4)),np.eye(4,dtype=int)[:1],np.ones((1,4),int)*N//2))
 for i,k0 in enumerate(ks):
  testpairs=rep if i%2==0 else [(2,0),(1,3),(3,2)]
  vals=direct_chunked(k0,r,testpairs)
  for exact,(sig,mu) in zip(vals,testpairs):
   n,inv,sgn=maps[(sig,mu)];kk=tuple(k0);ar=reps[n].transpose(inv)
   val=sgn*(ar[kk] if k0[3]<half else ar[tuple((-k0)%N)].conj())
   maxdirect=max(maxdirect,abs(exact-val))
 print("completed r",int(r),"normal",norm[j],"reality",maxre,"transverse",maxtr,"sample",maxdirect,"sec",time.time()-t0,flush=True)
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

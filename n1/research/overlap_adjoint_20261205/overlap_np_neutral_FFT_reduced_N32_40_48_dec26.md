# Neutral FFT spatial-permutation reduction and larger free denominator scan
Research-only; same raw neutral fixed-N β-first Gaussian coefficient. No physical extrapolation. Continuation of np-neutral-separable-FFT-large-volume-dec27.md. 
   
## Reduced FFT algorithm and rigorous elementary quadrature error
Spatial positive permutations preserve time separation. Pseudovector σ transforms with detπ; gauge link μ ordinary vector. For all 12 ordered μ≠σ, reconstruct bσμ(k) from representatives (σ,μ)=(0,1),(3,0),(0,3) by exact transpose of momentum spatial axes and parity sign. Norm multiplicities6,3,3. Full longitudinal subtraction reconstructs each σ, sums b·d to verify transversality explicitly. Reality and direct exact sample checks on representative and transformed components. This is finite symmetry of isotropic AP/periodic torus, not emergent continuum. 
Further isotropic free fα(p,t)=sinsα/h exp(−tω) are coordinate permutations of f0, so one FFT per quadrature gives four arrays by transposition. Memory O(3·number of r·V) accumulator, no dense spin or gauge matrix; overwrite accumulator by inverse FFT per component. 
Split [0,20] Laplace intervals [0,4] Gauss35, [4,8.5] Gauss17, [8.5,20] Gauss21 =73 nodes. On [a,b], derivative bound max_{z∈[2,14]} z^(2n)e^(-az) occurs at clamped z=2n/a. Sum Gauss remainder bounds1.951374605222921e−19, tail e^-40/2=2.1241771276457944e−18. Exact nodes/weights analytic bound, not float certification. Validation N12 all r2/3/4 against exact direct orbit normal to5e−19 absolute, reconstructed direct sample residual6.6–7.5e−18. This improves precision over earlier 128-node quadrature. 
   
## N32 actual full results
r8,12,16: Cnorm [5.6520606473259539e−7,6.5702479730068158e−8,2.8245582256795908e−8], Ch [1.5482948832330268e−9,7.1023817248882841e−10,5.3836746557051262e−10], total βΔ [5.667543596158284e−7,6.641271790255698e−8,2.878394972236642e−8], P03 [−2.428370998599222e−4,−6.967465259915466e−5,−4.451707746173686e−5], β(1−R) [.8009096904071047,1.1400407727524806,1.2103635901531753]. Cnorm*d^6/log d [.0712524856618807,.0789512770031202,.1709168874441702]; half-period r16 strong volume artifact. Harm fraction [.273186%,1.069431%,1.870374%]. Full reconstructed b direct sampled residual3.70e−18, reality5.23e−19, transverse3.31e−19, elapsed135s. N32 used three-component reconstruction and 73-node quadrature; N40 running new single FFT permutation optimization (validated N12).
   
## Free denominator scan and reconciliation
Define χ_N(d)=−π² d³ P03_N(d); continuum leading is χ→1. For raw ratio normal contribution,
 β(1−R)_norm / log d = (π⁴/12) [Cnorm d⁶/log d]/χ_N(d)^2.
Hence even if Cnorm quotient approaches72/π⁶, raw ratio slope can remain suppressed if lattice/period χ>1. Exact direct free momentum sums via low-memory spatial slice for N16,20,24,32,40,48,64,80,96,128. Selected χ:
|N|d4|d6|d8|d12|d16|
|---:|---:|---:|---:|---:|---:|
|16|1.72191978|1.52895138|2.14308888|—|—|
|20|1.71477329|1.43204240|1.39496074|—|—|
|24|1.71327966|1.41308124|1.27062122|1.87543295|—|
|32|1.71270359|1.40598397|1.22711353|1.18827865|1.79964291|
|40|1.71261637|1.40493052|1.22090147|1.10679864|1.20282597|
|48|1.71259627|1.40468965|1.21950121|1.08947609|1.09127196|
|64|1.71258808|1.40459199|1.21893805|1.08271472|1.05022983|
|80|1.71258678|1.40457664|1.21885009|1.08168026|1.04418286|
|96|1.71258648|1.40457304|1.21882952|1.08144046|1.04280125|
|128|1.71258635|1.40457156|1.21882106|1.08134237|1.04224080|
This cleanly separates large cutoff-distance correction (χ≈1.219 at d8 even at N128) vs finite period (χ≈1.800 at N32 d16, but χ≈1.042 at N128 d16). N128 not asserted infinite-volume exact; apparent stabilization is numerical. No fit/extrapolation.
   
## Exact reproducible free P/L scan
```python

import numpy as np,os,itertools,time
np.set_printoptions(precision=15)
for N in [16,20,24,32,40,48,64,80,96,128]:
 p=(2*np.arange(N)+1)*np.pi/N
 c=np.cos(p);s=np.sin(p)
 # spatial p1,p2,p3 grid; no 4D allocation
 cs=c[:,None,None]+c[None,:,None]+c[None,None,:]
 ss=s[:,None,None]**2+s[None,:,None]**2+s[None,None,:]**2
 c12=c[:,None,None]*c[None,:,None]
 rr=np.array([r for r in [4,6,8,12,16]if r<=N//2])
 P=np.zeros(len(rr));L=np.zeros(len(rr))
 for i in range(N):
  B=3-cs-c[i];om=np.sqrt(B*B+ss+s[i]**2);h=om+B
  P-=s[i]*np.sin(rr*p[i])*np.sum(1/h)/N**4
  L+=s[i]*np.sin(rr*p[i])*np.sum(c12/(om*h*h))/N**4
 print("N",N,"r",rr,"P",P,"chi",(-P*np.pi**2*rr**3),"L",L,flush=True)

```
   
## Standalone large-volume coefficient code (single FFT by permutation)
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
fbase0=(si[:,0]/h).reshape(shape)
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

acc=np.zeros((len(seps),3)+shape,complex)
pref1=np.exp(1j*np.pi*(1-seps)/N);pref2=np.exp(-1j*np.pi*(1+seps)/N)
t0=time.time()
for iz,(t,w) in enumerate(zip(nodes,weights)):
 # Isotropic AP grid makes all four fα exact coordinate permutations of f0.
 F0=spfft.fftn(fbase0*np.exp(-t*omega).reshape(shape),workers=2)
 F=[F0.swapaxes(0,a) for a in range(4)]
 Fn0=F0.reshape(-1)[neg].reshape(shape);Fn=[Fn0.swapaxes(0,a)for a in range(4)]
 for j,r in enumerate(seps):
  Fr=[np.roll(f,int(r),axis=3)for f in Fn]
  for k,(sig,mu,a,b) in enumerate(pairs):
   X=F[a]*np.roll(Fr[b],-1,axis=mu)-F[b]*np.roll(Fr[a],-1,axis=mu)
   Y=np.roll(F[a],-1,axis=mu)*Fr[b]-np.roll(F[b],-1,axis=mu)*Fr[a]
   acc[j,k]+=w*eps[a,mu,b,sig]*(pref1[j]*X+pref2[j]*Y)/(2*V)
 if iz in [0,17,35,53,len(nodes)-1]:print("progress",N,iz+1,"/",len(nodes),"sec",time.time()-t0,flush=True)
del F0,F,Fn0,Fn,Fr,X,Y
for j in range(len(seps)):
 for k in range(3):acc[j,k]=spfft.ifftn(acc[j,k],workers=2)
b=acc.reshape(len(seps),3,V)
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

## Analytic leading lattice correction in free P03 denominator
At small p, B=−1+p²/2−Σp_i⁴/24+O(p⁶), ω=1+p⁴/8−Σp_i⁴/8+O(p⁶), so h=ω+B=p²/2+p⁴/8−Σp_i⁴/6+O(p⁶). Consequently
 sin p4/h=2p4/p²−p4/2−p4³/(3p²)+(2/3)p4 Σp_i⁴/p⁴+O_symbol(|p|³).
Analytic −p4/2 cut off smoothly contributes rapidly decaying Fourier coefficient at nonzero d. With convention e^{-ipx}, sine transform p4³/p² at x=de4 is ∂_d³(1/(4π²d²))=−6/(π²d⁵). Sine p4 Σp_i⁴/p⁴ is −∂4 Σ∂_i⁴[−log|x|/(8π²)]=+12/(π²d⁵), since at x=de4 all four ∂_i⁴ log|x|=−6/d⁴. Thus sine correction from the two singular order+1 symbols is +2/(π²d⁵)+8/(π²d⁵), and
 P∞(d)=−1/(π²d³)−10/(π²d⁵)+O(d^-7), χ∞=1+10/d²+O(d^-4).
Remainder dyadic bound with order+3 near p=0 gives d^-7; AP alias from prior proof O(N^-3) for full P symbol gives χ_N=χ∞+O((d/N)^3). This is analytic *lattice* denominator correction. N128 d16 χ=1.0422408 versus leading1.0390625, d12 1.0813424 vs1.0694444. No claim remainder small at d4,6,8. Raw ratio suppression χ² remains substantial even after period deconfining.

## Real AP coordinate Fourier memory optimization for N48
Physical Fourier Fα(x)=i exp(iπ Σx/N) Rα(x), Rα real, globally odd and AP in each coordinate. Exact because fα real and odd under p→−p; AP grid sign inversion preserved. In both cross-correlation terms, phases e^{iπ(1-r)/N} and e^{-iπ(1+r)/N} cancel F phases, leaving minus real products. Use Gα(x)=Rα(−x+r e4)=−Rα(x−r e4), AP rolls with seam minus sign. Accumulate real hat b=−epsilon/(2V)∫[R_a(x)G_b(x+eμ)−R_b(x)G_a(x+eμ)+R_a(x+eμ)G_b(x)−R_b(x+eμ)G_a(x)]dt. Then only final IFFT to b complex. Isotropic Rα by swapping axes of R0. Half memory for accumulator and temporary arrays; one FFT per t. N12 test exact direct norms reproduced ≤5e−19 and sampled reconstructed b residual7.38e−18, reality2.71e−20. Unused real component of phase-removed F0 max2.2e−12 absolute due unnormalized FFT scale; final b checks confirm relative safety. Code for N48:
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
fbase0=(si[:,0]/h).reshape(shape)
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
acc=np.zeros((len(seps),3)+shape,float)
tw=np.exp(-1j*np.pi*np.sum(coords,axis=1)/N).reshape(shape)
def apshift(A,delta,axis):
 # returns A(x+delta), AP wrapped; |delta|<N
 R=np.roll(A,-delta,axis=axis);sl=[slice(None)]*4
 if delta>0:sl[axis]=slice(N-delta,N)
 elif delta<0:sl[axis]=slice(0,-delta)
 else:return R
 R[tuple(sl)]*=-1
 return R
t0=time.time();maximag=0.
for iz,(t,w) in enumerate(zip(nodes,weights)):
 z0=spfft.fftn(fbase0*np.exp(-t*omega).reshape(shape),workers=2)*tw
 maximag=max(maximag,np.max(abs(z0.real)))
 R0=z0.imag.copy();del z0
 R=[R0.swapaxes(0,a) for a in range(4)]
 for j,r in enumerate(seps):
  Fr=[-apshift(f,-int(r),3)for f in R]
  for k,(sig,mu,a,b) in enumerate(pairs):
   X=R[a]*apshift(Fr[b],1,mu)-R[b]*apshift(Fr[a],1,mu)
   Y=apshift(R[a],1,mu)*Fr[b]-apshift(R[b],1,mu)*Fr[a]
   acc[j,k]-=w*eps[a,mu,b,sig]*(X+Y)/(2*V)
 if iz in [0,17,35,53,len(nodes)-1]:print("progress",N,iz+1,"/",len(nodes),"sec",time.time()-t0,flush=True)
del R0,R,Fr,X,Y
print("physical real-ish transform residual",maximag,flush=True)
# Convert final real accumulator to complex b once per component.
b=np.empty((len(seps),3,V),complex)
for j in range(len(seps)):
 for k in range(3):b[j,k]=spfft.ifftn(acc[j,k],workers=2).reshape(V)
del acc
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

## N40 full r8/12/16, single isotropic FFT per quadrature
Cnorm [5.6190170254528074e−7,5.9078614400493587e−8,1.3980792463691565e−8], Ch [6.5627815091650957e−10,2.8496479416588898e−10,1.7018724496206913e−10], βΔ total [5.625579806961973e−7,5.9363579194659477e−8,1.4150979708653635e−8]. P03 [−2.4160777728766546e−4,−6.489707638887465e−5,−2.9753845383442345e−5], χ [1.2209014692125493,1.1067986374481713,1.2028259669842118]. β(1−R) [.8030900110530182,1.1745961344200018,1.3320454961414325], Cnorm d⁶/log [.0708359225107321,.0709917200942312,.0845991953776115]. Harm fractions [.11666%,.48003%,1.20265%]. Reality3.08e−18, transverse3.61e−19, direct sample3.25e−18, elapsed305s, all source calculations complete. N32→40 ratio changes .272%,3.03%,10.05%; d8 fixed r well stabilized.
Denominator-corrected ordinary ratio χ² β(1−R)_normal=(π⁴/12) Cnorm d⁶: N32 [1.2027212379479006,1.5925294853039877,3.8467031438694965]; N40 [1.1956897730919185,1.4319769325332472,1.904013089017834]. N40 difference slopes vs ln d: d8→12 .5827558394452413 (close to theoretical6/π²=.6079271), d12→16 1.6408257645728197 (still period-contaminated at d/N=.4). This is finite diagnostic only, not fit or continuum source matching. N48 real AP accumulator session76612 launched after N40 completed, bounded memory no overlapping large job.

## Stronger hypercubic AP free denominator finite-period correction (proof sketch)
In addition to analytic χ∞=1+10/d²+O(d^-4), one can improve the loose free P symbol alias O(N^-3) by symmetry. Let G_N(x)=N^-4 Σ_{p∈AP, all integer modes} e^{-ipx}/p² as continuum AP Green distribution on side N, and G∞=1/(4π²|x|²). Difference H_N is harmonic and smooth in |x|<N, since source δ at origin cancels and all other AP images at distance≥N. H_N(x)=N^-2 H_1(x/N). Coordinate reflection and permutation symmetry of all-axis AP spin structure imply H_1 even in each coordinate and isotropic quadratic Taylor term c|x|². Harmonicity forces c=0. Thus ∂4 H_N(de4)=O(d³/N⁶) for d≤N/2, by bounded fourth derivatives on unit half-ball; no conditional image differentiation needed. Leading P symbol 2p4/p² corresponds proportional derivative of this Green, hence leading finite period P correction O(d³/N⁶).
Use smooth even low-p cutoff χ supported strictly inside Brillouin zone. Its AP finite sum is same as cutoff continuum AP sum over all integer modes. High-pass continuum p4/p² is smooth near zero, symbol order−1 at infinity; sufficiently many derivatives integrable, giving rapidly decaying Fourier tail off zero. Poisson aliases of this high-pass distribution therefore O(N^-M) for arbitrary M>4 (justify Gaussian regularization if desired). The remaining periodic lattice symbol f=sin p4/h−χ(p)2p4/p² is odd in p4 and even spatial axes, symbol order+1 at zero. Its Fourier transform O(|x|^-5), gradient O(|x|^-6) by same dyadic estimate (differentiating inserts p). AP aliases then absolutely summable; pair n,−n cancels at x=0 because odd, and mean value for x=de4 yields O(d/N⁶ Σ_{n≠0}|n|^-6)=O(d/N⁶). Combined P_N−P∞=O(d³/N⁶+d/N⁶), so χ_N−χ∞=O((d/N)^6+d⁴/N⁶). All constants uniform d≤N/2 and even isotropic N. This sharpens denominator period effect only; no analogous stronger claim for Cnorm or physical continuum. Numerical N32→128 d8 χ differences ~N^-6 consistent. 

## N48 retry FULL r8/12/16, memory-lean spatial-region DCT implementation
Initial old real-full job completed73 quadrature nodes but OOM exit137 before final inverse/validation; no scalar result from that run. Retried using exact spatial-region algorithm, AP half-cube DCT/DST and one-r-at-a-time finalization with no full AP momentum arrays; quadrature43.1s, complete102.3s, no OOM. Accumulated 5,719,824 real coefficients vs47,775,744 full three-representative. Direct closed b checks streamed AP q chunks131072, no memory-heavy full shift arrays. 
Cnorm [5.6134474630826550e−7,5.7807168377074613e−8,1.1977354999109420e−8], Ch [3.2428223597704177e−10,1.4021617307810885e−10,7.8030921763533003e−11], βΔ total [5.6166902854424254e−7,5.7947384550152723e−8,1.2055385920872953e−8]. P03 [−2.413306762323467e−4,−6.388137001856555e−5,−2.699437673025427e−5], χ [1.2195012117814477,1.0894760939799686,1.0912719641869586]. β(1−R) [.8036633642109724,1.1833252991573635,1.3786475791517432], per-g² /4. Norm*d⁶ [.147153157176234,.1726112798592508,.2009466719287386], normalized log quotient [.0707657100364356,.0694638890656021,.0724761917686832] vs analytic .0748916260773. Harmonic fractions [.057735%,.241972%,.647270%]. Exact reality0, transverse5.45e−19, direct streamed sample max2.90e−18. Analytic reciprocal quadrature error≤1.951374605e−19 plus tail2.124177128e−18, float samples independent. 
At fixed r8/12/16 N40→48 raw ratios change .071%,.743%,3.50%; χ approaches high-N lattice values in earlier scan. At r/N=[1/6,1/4,1/3], ordinary normalized log quotient within3–7% below analytic coefficient, not proof asymptotic. Corrected ordinary ratio χ²·β(1−R)_normal=(π⁴/12)Cnorm d⁶=[1.1945046069433871,1.401158989442119,1.6311693882405265]; adjacent log slopes [.5096724190718861,.799529831101867] vs6/π²=.6079271. Volume effects substantially decreasing yet d16 still period dependent. All N32/40/48 requested actual computations complete. Scope finite β-first free coefficients, no physical extrapolation. Recommended next memory-lean half-spectrum code in np-neutral-DCT-spatial-region-FFT-dec27.md (validated N12). 

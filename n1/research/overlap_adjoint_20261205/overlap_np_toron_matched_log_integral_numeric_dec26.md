# Numerical matched 1/logβ toron coefficient: regular-flat integral with exact finite determinant
Research-only. Evaluate finite regular-flat modulus ​I_N/L_N for raw K–S, then add core −8P03/(3V) as in overlap_np_fixed_volume_toron_local_KS_dec26.md §6. This is numerical evidence for the fixed-N matched expansion conditional on its chart estimates, not interval proof, continuum, physical Ward current or NP-instanton coefficient.
 
## Exact finite modulus density and regular source
Use fundamental commuting holonomies exp(iσ·n θμ), θ mod π because multiplication by flat center changes no adjoint or plaquette factors; use θ∈[-π/2,π/2]^4, global axis and discrete Weyl constants cancel in ratio. Gauge flat Hessian: each real nonzero color Fourier mode λ(k)=4Σ sin²(qμ/2), normal three transverse link directions contribute λ^-3/2; orbit Jacobian sqrt det d0†d0 gives λ^1/2, hence λ^-1 per real mode. Charged pair λ^-2 each k in a single complex twisted sector; neutral and holonomy tangent metric factors constant. Pf for real charged pair is one product det D over complex charged sector; det D=[(ω+B)/(2ω)]² with B=3−Σ cos p, ω²=B²+Σ sin²p. Neutral Pf constant. W collar at flat is constant. 
For isotropic N, q=k+2θ/N, qf=p+2θ/N, define scaled relative density:
log w = log(16/N⁴)−2log λ(q,k0)−2Σ_{k≠0}log(λ(q)/λ(k)) + Σ_AP log(detD(qf)/detD(p)).
Then w∼|θ|^-4; leading vacuum log coefficient in this normalization L=2π²/4=π²/2. 947local independently confirmed gauge determinant, Pf multiplicity, factor and central radial normalization. Stable use ω+B=Σ sin²p/(ω−B) for B<0, log density handles saturated AP zero. Quadrature avoids exact corner zero; polynomial minor extension yields weighted response there. At θ→π/2 corner, N4 r2 log w goes −20.55,−38.97,−57.39,−75.81 for distances1e−2,−4,−6,−8; weighted K−K* decreases ~1e−12 to1e−36. No unweighted division at singular point.
 
Gauge clover charged planar A=(0,1,i,−i,1,0), with left-link perturbation, background transport shifts every phased linear leaf by q; L plane coefficients −¼(1+e^{-iq_m})(1+e^{-iq_n})(d_n A_m−d_m A_n), d=1−e^{iq}. Gauge covariance transverse λ^-1, Ld=0. Thus A-clover scalar symbol |A L|²/λ. Simplify with c_i=cos(q_i/2),s_i=sin(q_i/2):
 |A L|²=4[(c1²+c2²)(c3²s3²+c4²s4²)+(c3²+c4²)(c1²s1²+c2²s2²)].
Let Cplus=Σ_k exp(−i q4 r)|A L|²/(V λ). Fermion plus P03(p)=(-sin p3−i sin p4)/(ω+B), twisted phase at same separation. Opposite charged pairing from gauge invariant F^a X^a implies K=2(C0P0 + Cplus Pminus + Cminus Pplus). Shifted Fourier phases cancel in products (constant background versus twisted boundary convention). For real integrated part use Cminus=conj Cplus and Pplus decomposed spatial and temporal pieces; Pminus=conj(Tplus−Rplus), with Tplus weighted −i sin qf4/(ω+B), so Re K=2 Re(C0 P0)+4 Re(conj Cplus Tplus). Fast scalar formula matches direct two-charge complex calculation on64 random θ at N6 to5.64e−18; log density agrees3.29e−13. Reflections every θ coordinate leave Re K invariant (numerical check6.94e−18), and θ1↔θ2 symmetry. K→K*=W0+8P03/V as θ→0; tested several directions r=1e−2,1e−3,1e−4 with K−K*=O(r²), w r⁴→|α|^-4. This independently tests factor8 and center subtraction, not proof all matched chart estimates.
 
## Quadrature
Split positive orthant into maximal coordinate sectors θ=r α with α_m=1, other α∈[0,1], r=(π/2)x, x∈[0,1]. Volume r³(π/2)dx d³α, multiply16 signs, use max coordinate0 twice,2 and3 once (axis1 symmetry). Integrand r³ w (K−K*) tends O(r) at center and vanishes smoothly at AP corner. Integrate with scrambled Sobol independent replicates and deterministic tensor Gauss-Legendre. Divide by π²/2. Core add −8P03/(3V).
 
## Numerical evidence (initial)
N4 r2: scrambled Sobol 8×4096 points (three max sectors per point), I/L=−.008969670387258847, replicate SE1.5202822433160737e−7, core +.00039587738854261366, matched coefficient −.008573792998716233. 4×4096 multi-separation QMC independently (same first seeds) N4 r1 I/L≈−.00540767 SE1.78e−7, core +.00103547, total≈−.0043722; r2 agrees. Tensor Gauss orders6,8,10,12 all agree to printed 8 digits N4 r1 I/L −.00540772, total −.00437226; r2 −.00896957, total −.00857369. Higher precision refinement underway. N6 tensor Gauss orders6,8 agree r1 I/L≈−.00041451 total −.00021284; r2 −.00060846 total −.00056070; r3 −.00053743 total −.00051197. N6 sep2 QMC replicates running. These are nonzero numerical signs for matched finite coefficient, not rigorous error interval or uniform-in-N result. Full C2(g²) previous toron-deleted coefficient is mathematically different; 1/logβ dominates every positive power of g as β→∞ at fixed N.
 
## Reproducible multi-separation Gauss quadrature
Set N=4 or6. Current default tensor orders6,8,10,12,16; use fewer for time. Code computes all r=1..N/2. For independent Sobol replace final loop with code shown afterwards.
```python

import numpy as np,itertools,os,math
np.set_printoptions(precision=16)
N=int(os.getenv("N","4"));V=N**4;sep=int(os.getenv('SEP','2'))
sites=np.array(list(itertools.product(range(N),repeat=4)));k=2*np.pi*sites/N;p=k+np.pi/N
planes=list(itertools.combinations(range(4),2))
A=np.array([0,1,1j,-1j,1,0],complex)
def dsym(q):
 d=1-np.exp(1j*q);la=np.sum(abs(d)**2,axis=-1)
 return d,la
def gsl(q):
 # A L: raw clover sign included by L = -1/4... (d_n A_m-d_m A_n).
 d,la=dsym(q);r=np.zeros_like(d)
 for i,(m,n) in enumerate(planes):
  w=-A[i]*(1+np.exp(-1j*q[...,m]))*(1+np.exp(-1j*q[...,n]))/4
  r[...,m]+=w*d[...,n];r[...,n]-=w*d[...,m]
 num=np.sum(abs(r)**2,axis=-1)
 return np.divide(num,la,out=np.zeros_like(num),where=la>1e-28)
def spin(q):
 s=np.sin(q);B=3-np.sum(np.cos(q),axis=-1);s2=np.sum(s*s,axis=-1);om=np.sqrt(B*B+s2)
 # stable t=(1+B/omega)/2, and reciprocal ω+B.
 den=np.where(B<0,s2/(om-B),om+B)
 pp=(-s[...,2]-1j*s[...,3])/den
 t=den/(2*om)
 return pp,2*np.log(t)
g0=dsym(k)[1];_,pf0=spin(p)

seps=np.arange(1,N//2+1)
C0=np.mean(np.exp(-1j*k[:,3,None]*seps)*gsl(k)[:,None],axis=0);P0=np.mean(np.exp(-1j*p[:,3,None]*seps)*spin(p)[0][:,None],axis=0)
W0=6*C0*P0;Kstar=W0+8*P0/V
print("N",N,"seps",seps,"C0",C0,"P0",P0,"W0",W0,"Kstar",Kstar,flush=True)
def evaluate(theta):
 # theta shape (B,4), all center-folded [-π/2,π/2].
 theta=np.asarray(theta);sh=2*theta[:,None,:]/N
 q=k[None,:,:]+sh;qf=p[None,:,:]+sh
 la=dsym(q)[1]
 lp=spin(qf)[1]
 # scaled relative regular modulus weight, center r^-4.
 logw=math.log(16)-4*math.log(N)-2*np.log(la[:,0])-2*np.sum(np.log(la[:,1:]/g0[None,1:]),axis=1)+np.sum(lp-pf0[None,:],axis=1)
 Cp=np.mean(np.exp(-1j*q[:,:,3]*sep)*gsl(q),axis=1)
 Cm=np.mean(np.exp(-1j*(k[None,:,:]-sh)[:,:,3]*sep)*gsl(k[None,:,:]-sh),axis=1)
 Pp=np.mean(np.exp(-1j*qf[:,:,3]*sep)*spin(qf)[0],axis=1)
 Pm=np.mean(np.exp(-1j*(p[None,:,:]-sh)[:,:,3]*sep)*spin(p[None,:,:]-sh)[0],axis=1)
 K=2*(C0*P0+Cp*Pm+Cm*Pp)
 return logw,K

def evaluate_fast(theta):
 theta=np.asarray(theta);sh=2*theta[:,None,:]/N
 q=k[None,:,:]+sh;qf=p[None,:,:]+sh
 s=np.sin(q/2);c=np.cos(q/2)
 la=4*np.sum(s*s,axis=-1)
 # explicit |A L|² even in each momentum component
 num=4*((c[...,0]**2+c[...,1]**2)*(c[...,2]**2*s[...,2]**2+c[...,3]**2*s[...,3]**2)+(c[...,2]**2+c[...,3]**2)*(c[...,0]**2*s[...,0]**2+c[...,1]**2*s[...,1]**2))
 f=np.sin(qf);B=3-np.sum(np.cos(qf),axis=-1);f2=np.sum(f*f,axis=-1);om=np.sqrt(B*B+f2);den=np.where(B<0,f2/(om-B),om+B)
 logw=math.log(16)-4*math.log(N)-2*np.log(la[:,0])-2*np.sum(np.log(la[:,1:]/g0[None,1:]),axis=1)+2*np.sum(np.log(den/(2*om))-pf0[None,:]/2,axis=1)

 phase=np.exp(-1j*q[:,:,3,None]*seps)
 Cp=np.mean(phase*(num/la)[:,:,None],axis=1)
 phase=np.exp(-1j*qf[:,:,3,None]*seps)
 T=np.mean(phase*(-1j*f[...,3]/den)[:,:,None],axis=1)
 K=2*(C0*P0).real[None,:]+4*np.real(Cp.conj()*T)
 return logw,K

from scipy.stats import qmc
def integrate(points,batch=128):
 npts=len(points);vals=np.zeros((npts,len(seps)))
 for a in range(0,npts,batch):
  b=min(npts,a+batch);u=points[a:b];r=(np.pi/2)*u[:,0]
  for m,weight in [(0,2),(2,1),(3,1)]:
   theta=np.ones((len(u),4));theta[:,[j for j in range(4)if j!=m]]=u[:,1:];theta*=r[:,None]
   lw,K=evaluate_fast(theta);vals[a:b]+=weight*16*(np.pi/2)*(r**3*np.exp(lw))[:,None]*(K-Kstar.real[None,:])
 return vals

from numpy.polynomial.legendre import leggauss
for order in [6,8,10,12,16]:
 u,w=leggauss(order);u=(u+1)/2;w=w/2
 pts=np.array(list(itertools.product(u,repeat=4)));weights=np.prod(np.array(list(itertools.product(w,repeat=4))),axis=1)
 vals=integrate(pts);iq=weights@vals/(np.pi**2/2);core=-8*P0.real/(3*V)
 print("GAUSS",order,"I/L",iq,"core",core,"total",iq+core,flush=True)

```
Scrambled replicate loop:
```python
power=int(os.getenv("POWER","12"));reps=int(os.getenv("REPS","8"))
results=[]
for seed in range(reps):
 pts=qmc.Sobol(4,scramble=True,seed=62501+seed).random_base2(power)
 vals=integrate(pts)
 vv=vals.mean(axis=0)/(np.pi**2/2)
 results.append(vv)
 print("QMC",seed,"points",len(pts),"I/L",vv,"minmax f",vals.min(),vals.max(),flush=True)
arr=np.array(results);core=-8*P0.real/(3*V)
print("QMC_FINAL","N",N,"sep",sep,"power",power,"reps",reps,"I/L",arr.mean(axis=0),"SE",arr.std(axis=0,ddof=1)/np.sqrt(reps),"core",core,"total",arr.mean(axis=0)+core,flush=True)

```

## Final high-precision deterministic refinement and independent QMC
N4 tensor Gauss orders 6/8/10: 
- r1 regular I/L = −.0054077233152262 / −.0054077227599346 / −.0054077227804827; core +.0010354675331332; total −.0043722557820930 / −.0043722552268014 / −.0043722552473495.
- r2 regular I/L = −.0089695700964212 / −.0089695694159139 / −.0089695694389166; core +.0003958773885426; total −.0085736927078786 / −.0085736920273712 / −.0085736920503740.
- Orders12 and16 agree to printed 8-digit precision; order8→10 variation ~2e−11. Independent 8×4096 Sobol r2 total −.008573792998716233, replicate SE1.52e−7.
N6 tensor Gauss orders6/8/10:
- r1 regular −.0004145126417714 / −.0004145125066385 / −.0004145125082296; core +.00020167381557172092; total −.0002128388261997 / −.0002128386910668 / −.0002128386926579.
- r2 regular −.0006084598875937 / −.0006084597464128 / −.0006084597479308; core +.000047758274391638404; total −.0005607016132020 / −.0005607014720212 / −.0005607014735392.
- r3 regular −.0005374276370388 / −.0005374275301704 / −.0005374275314630; core +.000025453526767078916; total −.0005119741102717 / −.0005119740034033 / −.0005119740046959.
- Order12 agrees printed 8-digit precision; order8→10 variation ≤1.6e−12. Independent 8×4096 Sobol r2 I/L −.0006084693867885574, SE1.1440943556969394e−8, total −.000560711112396919.
All runs completed. Numerical convergence diagnostics, not certified quadrature errors. Stable finite sum and center/zero treatment; signs clearly negative numerically, rigorous interval certificate being investigated independently by 944math. 

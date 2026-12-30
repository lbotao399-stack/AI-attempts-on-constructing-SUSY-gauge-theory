# Matched analytic subleading constant for infinite-volume bare neutral normal coefficient
Research-only. After β-first explicit free Gaussian coefficient, then infinite periodic volume, then d→∞. Independent extension of np-neutral-closed-vertex-asymptotic-audit-dec27.md. No physical Ward normalization, actual diagonal β~logN, or continuum interaction claim.
 
## Matched constant representation
Let A=72/π⁶. Exact closed vertex wσμ derived previously. At fixed nonzero gauge k, q→0 endpoint:
 aσμ(k)=−i [(1+e^{-ikμ})/2] ε_{ρμ4σ} sin kρ/[π²(ω(k)+1)h(k)].
This follows from h(q)~|q|²/2 and Fourier ∫e^{-iq4d}q4/q²=−i/(2π²d³). Endpoint p=0 has same sign plus e^{ik4d}. Hence d³ b(k;d)→a(k)(1+e^{ik4d}) up to vanishing errors uniformly away from k=0 (oscillatory factor retained). Exact a transverse: ((1+e^{-ikμ})/2)(1−e^{ikμ})=−i sin kμ, contracted with ε sin kρ gives0.
Define H(k)=192 Σ a G a* single endpoint:
 H(k)=192/π⁴ · [Σ_{ρ≤3} sin² kρ Σ_{μ≤3,μ≠ρ} cos²(kμ/2)]/[λ(k)(ω+1)² h²],
 λ=4Σ sin²(kμ/2). Small k H0(k)=384/π⁴ |k_spatial|²/|k|⁶. H−H0 has integrable order−2 (even Taylor corrections). 
Soft continuum rescaled b at k=K/d, q=u/d:
 Bσμ(K)=2 ε_{ρμτσ}Kρ ∫ e^{-iu4}uτ/[u²(u+K)²] d⁴u/(2π)^4.
Feynman shift ℓ=u+tK, epsilon kills shift numerator, only τ=4 survives. Fourier (ℓ²+m²)^−2=K0(mr)/(8π²), derivative at r=1 gives −i mK1(m)/(8π²), m=|K|√t(1−t). Thus B=−i ε_{ρμ4σ}Kρ/(4π²) J(s,u), s=|K|,u=K4/s, J=∫₀¹ e^{isut} mK1(m)dt. Angular summed soft density for 192 ∫ B G B*:
 D(s)=6/π⁷ s³ ∫_{−1}^1(1−u²)^{3/2}|J(s,u)|²du.
 
The analytic constant is
 lim_{d→∞}[d⁶ Cnorm,∞(d)−A log d]
 = 2∫_{BZ}[H(k)−H0(k)·1_{|k|<1}]d⁴k/(2π)^4
   + ∫₀¹ D(s) ds + ∫₁∞[D(s)−A/s]ds.                 (*)
This is finite convergent exact integral representation, no external literature constant assumed.
 
Matching proof: split k into |k|≤R/d, R/d<|k|<δ, |k|≥δ with R>1 fixed then δ small fixed. Soft rescale K fixed, direct endpoint Riemann/infinite Fourier scaling gives d²b→B; uniform bound near K=0 from prior b≤κ/d guarantees dominated compact integration. Hard |k|≥δ endpoint approximation gives integrated d⁶ bGb→2∫ H via Riemann-Lebesgue oscillatory phase; compact separated singular endpoint estimates as previous asymptotic proof. Intermediate use previous endpoint uniform error O(d^-3+κ^-2 d^-4) or freeze exact a, nominal scale κ^-1 d^-3; relative O(κ+1/(κd)). Squared-product radial error integrals from R/d toδ bounded O(δ+1/R), no log divergence. Replace H by H0 there, O(δ²); oscillatory cos angular tail from K≥R bounded O(R^-1) or stronger by angular Bessel/IBP. Constant piece integrated A log(δd/R). Combine d→∞ first, R→∞, δ→0, obtaining (*). This is sharper than earlier o(log d) proof; constant exists in infinite-volume explicit Gaussian response. It does NOT prove same constant in joint d/N→0 without a stronger quantitative finite-volume difference estimate (prior relative o(log d) insufficient to guarantee o(1)).
 
## Soft tail and numerical evaluation
Use symmetry t↔1−t, endpoint t=z²/s². At large s, same-endpoint amplitude
 A_end(s,u)=∫₀^{1/2} e^{isut} mK1(m)dt
 =4/s² [1+8iu/s+(16−96u²)/s²+O(s^-3)].
Derive with m=z(1−z²/(2s²)+...), (zK1)'=−zK0, ∫z²K1=2, ∫z⁴K1=16, ∫z⁶K1=384, ∫z⁵K0=64. Exponential tails allow uniform expansion in bounded u. Full J=A_end+e^{isu}A_end*. Nonosc |A_end|²=16/s⁴[1+(32−128u²)/s²+O(s^-3)]; weighted angular mean u²=1/6 gives
 D(s)=A/s + (32A/3)/s³ + O(s^-4)+oscillatory O(s^-7/2).
Angular phase integral with (1−u²)^{3/2} decays O(s^-5/2) (Bessel J2/s²); polynomial factors from expansion preserve that decay. Thus tail beyond R = (32A/3)/(2R²)+O(R^-5/2) conservatively. This proves convergence, gives analytic tail correction but no explicit certified remainder constant.
Numerical hard integral split max coordinate sectors (16 signs,3 spatial/1 temporal symmetry), radial spherical cutoff split at r=1/|α|, tensor Gauss:
orders8 .017857281905973063,12 .017857285820086718,16 .01785728583728401,20 .01785728583732631,24 .017857285837326504,32 .017857285837326514.
For soft angular integral use ∫(1−u²)^{3/2} exp(iuz)du=3π J2(z)/z², stable at zero (1/8 ratio). By endpoint symmetry J double integral on half t gives factor2 and same/opposite endpoint kernel, t=z²/s² Gauss. Integrate s by composite Gauss, subtract A/s above1.
Q128 tail-corrected combined hard+soft at R32 −.028275161040503108, R64 −.02827121190663122, R100 −.028270839786008, R160 −.028270844355326452, R200 −.028270826746097114, R256 −.028270827224119867, R512 −.028270827165538623. Approximate constant **−0.0282708272** (empirical stability ~1e−8; not interval-certified). Soft corrected −.04612811300286514. This may explain negative finite residual at d12/16, but no extrapolation from finite N.
 
## Reproducible integration code
Hard:
```python

import numpy as np,itertools,math
from numpy.polynomial.legendre import leggauss
np.set_printoptions(precision=16)
A=72/np.pi**6
# H(k) with single endpoint (192), outer constant factor2.
def H(k):
 s=np.sin(k);c=np.cos(k);m=3-np.sum(c,axis=-1);omega=np.sqrt(m*m+np.sum(s*s,axis=-1))
 h=np.where(m<0,np.sum(s*s,axis=-1)/(omega-m),omega+m)
 la=4*np.sum(np.sin(k/2)**2,axis=-1);cv=np.cos(k/2)**2
 num=np.sum(s[:,:3]**2*(np.sum(cv[:,:3],axis=-1)[:,None]-cv[:,:3]),axis=-1)
 return 192/np.pi**4*num/(la*(omega+1)**2*h*h)
def H0(k):
 kap2=np.sum(k*k,axis=-1)
 return 384/np.pi**4*np.sum(k[:,:3]**2,axis=-1)/kap2**3
for order in [8,12,16,20,24,32]:
 x,w=leggauss(order);u=(x+1)/2;w=w/2
 # max sectors: three spatial equivalent, one temporal; all 16 signs
 pts=np.array(list(itertools.product(u,repeat=4)));weights=np.prod(np.array(list(itertools.product(w,repeat=4))),axis=1)
 val=0.
 for m,mult in [(0,3),(3,1)]:
  alpha=np.ones_like(pts);alpha[:,[i for i in range(4)if i!=m]]=pts[:,1:]
  rcut=1/np.sqrt(np.sum(alpha*alpha,axis=-1))
  # radial max r, split spherical cutoff |k|=1.
  r=pts[:,0]*rcut;k=alpha*r[:,None]
  v1=(H(k)-H0(k))*r**3*rcut
  r=rcut+pts[:,0]*(np.pi-rcut);k=alpha*r[:,None]
  v2=H(k)*r**3*(np.pi-rcut)
  val+=mult*np.sum(weights*(v1+v2))
 hard=2*16/(2*np.pi)**4*val
 print("order",order,"lattice hard const",hard,flush=True)

```
Soft (Q128; extend intervals to512 and tail-correct):
```python

import numpy as np,math,os
from scipy.special import k1,jv
from numpy.polynomial.legendre import leggauss
A=72/np.pi**6
qorder=int(os.getenv("Q","96"))
z0,zw=leggauss(qorder);z0=(z0+1)/2;zw=zw/2
def jk(x):
 # J2(x)/x² stable small x
 return np.where(abs(x)<1e-4,1/8-x*x/96+x**4/3072-x**6/184320,jv(2,x)/np.where(x==0,1,x*x))
def D(s):
 cap=min(s/np.sqrt(2),80.)
 z=z0*cap;t=(z/s)**2;mass=z*np.sqrt(1-t)
 w=zw*cap*2*z/s**2*(mass*k1(mass))
 sep=s*(t[:,None]-t[None,:]);opp=s*(1-t[:,None]-t[None,:])
 return 36/np.pi**6*s**3*(w@( (jk(sep)+jk(opp))@w))
for s in [1,2,4,8,16,32,64,128,256,512,1024]:
 v=D(s);print("s",s,"sD",s*v,"resid",s*v-A,"scaled s²resid",(s*v-A)*s*s,flush=True)
# composite Gauss integrate D(s)-A/s over [1,R]
x,w=leggauss(24)
def integ(a,b,reg):
 ss=(a+b)/2+(b-a)/2*x
 vals=np.array([D(t)-(A/t if reg else 0)for t in ss])
 return (b-a)/2*(w@vals)
val=integ(0,1,False)
for a,b in [(1,2),(2,4),(4,8),(8,16),(16,32),(32,48),(48,64),(64,80),(80,100),(100,120),(120,140),(140,160),(160,180),(180,200),(200,220),(220,240),(240,256)]+[(a,a+16)for a in range(256,512,16)]:
 val+=integ(a,b,True)
 if b in [8,16,32,64,100,160,200,256,512]:print('R',b,'soft const partial',val,'tail corrected',val+A*(32/3)/(2*b*b),'total',val+A*(32/3)/(2*b*b)+.017857285837326514,flush=True)

```

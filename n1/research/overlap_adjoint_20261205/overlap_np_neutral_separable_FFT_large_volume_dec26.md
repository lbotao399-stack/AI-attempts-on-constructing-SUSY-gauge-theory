# Separable Laplace FFT neutral normal coefficient: larger volume
Research-only continuation of overlap_np_neutral_closed_vertex_asymptotic_audit_dec26.md. Same fixed-N β-first bare neutral coefficient, no continuum/physical normalization. Use exact closed wσμ(p,q)=b_v ε_{ρμτσ} sin pρ sin qτ/[h_p h_q(ωp+ωq)], b_v=(e^{iqμ}+e^{-ipμ})/2. Only reciprocal denominator is quadrature approximated; all other lattice finite symbols exact mathematical formulas, evaluated floating-point.
 
## Derivation and error
Represent 1/(ωp+ωq)=∫₀∞ exp(−t(ωp+ωq))dt. Free Wilson mass one ω²=13−6Σcos p+2Σ_{i<j}cos p_i cos p_j is multilinear on cos cube, hence extrema at vertices and 1≤ω≤7. Truncate T=20: uniform tail ≤e^-40/2=2.1241771276e−18. Exact Gauss-Legendre n=128 quadrature on [0,T] derivative bound
 T^(2n+1)14^(2n)(n!)^4/[(2n+1)((2n)!)^3] ≤8.09111076e−34.
This is analytic truncation/quadrature error with exact nodes/weights; floating nodes and matrix operations not interval-certified. AP all sin components have magnitude≥sin(π/N) for even N. h>0, |s_i|/h ≤max(1,4/sin(π/N)) using h≥ω if B≥0 and h=|s|²/(ω−B) otherwise. Hence uniform analytic b error ≤2(4/sin(π/N))² times reciprocal error; at N24 ≤4.0e−15 conservatively. Actual direct sample differences much smaller (~3e−16). 
 
For fixed t let fα(p)=sin pα e^{-tωp}/h_p; Fα(x)=FFTN of f on AP momentum index n (not p phase). b(k;r)=1/V Σ_q f_a(q+k)f_b(q)e^{-iq4r} (e^{iqμ}+e^{-i(q+k)μ})/2 minus a↔b, epsilon. FFT in gauge k: cross-correlation identity FFT_k Σ_q f(q+k)g(q)=F(x)G(−x). AP plane waves shift integer FFT indices with phases:
first term = e^{iπ(1-r)/N}[F_a(x)F_b(-x+r e4-eμ)−F_b(x)F_a(...)]/(2V);
second = e^{-iπ(1+r)/N}[F_a(x+eμ)F_b(-x+r e4)−F_b(x+eμ)F_a(...)]/(2V).
Accumulate both times quadrature and epsilon, inverse FFT only once per spin pair/r. This computes all k simultaneously, O(N_quad V logV) arithmetic O(V) memory with finite fixed spin/separation indices. No need orbit reduction. Full variance has explicit projection Σ (||b||²-|b·d|²/λ)/λ, k≠0, prefactor192/V. Reality and transverse checks all modes. Direct b check at 12 random, 4 minimum, one Nyquist k per separation. No assumption pure transverse until checked.
 
Validation: N4 r1/2 FFT normal [6.334372871105202e−5,6.646987132002431e−5] vs exact direct [6.334372871103134e−5,6.646987132000451e−5]. N12 r2/3/4 FFT [9.220042598591013e−5,4.102772684092939e−5,1.684281876925776e−5] vs direct [9.220042598588542e−5,4.102772684091915e−5,1.6842818769253747e−5]. Direct b sample residual ≤3.37e−16. This confirms ~3e−13 relative float accuracy in final norm. 
   
## Larger volume results
N16 r4/6/8: C_norm [1.606298450706707e−5,2.928158117966131e−6,1.332782273248439e−6], C_h [7.291314514667174e−8,4.050300832880633e−8,3.185334627581860e−8], total βΔ [1.613589765221374e−5,2.968661126294938e−6,1.364635619524258e−6], P03 [−.0027260460971268,−.0007171998316632,−.0004241021529330], β(1−R) [.1809445445100094,.4809489950427962,.6322582466932359], g² coefficient /4. Harmonic fractions [.45187%,1.36435%,2.33420%]. Reality2.21e−18, transverse1.44e−18, direct b sample1.86e−16, elapsed24s. At half period r8 finite periodic effects large. N20 and N24 running sessions87850,62982.
 
## Reproducible standalone code
Use N=16/20/24 SEPS=4,6,8 QUAD=128 OPENBLAS_NUM_THREADS=2. 
 
```python

import numpy as np,itertools,os,math,time
from numpy.polynomial.legendre import leggauss
np.set_printoptions(precision=16)
N=int(os.getenv("N","4"));shape=(N,)*4;V=N**4
seps=np.array([int(x)for x in os.getenv("SEPS","1,2").split(",")]);assert np.all((seps>0)&(seps<=N//2))
nquad=int(os.getenv("QUAD","128"));T=20
coords=np.stack(np.indices(shape),axis=-1).reshape(V,4);kp=2*np.pi*coords/N;ap=kp+np.pi/N
si=np.sin(ap);B=3-np.sum(np.cos(ap),axis=1);omega=np.sqrt(B*B+np.sum(si*si,axis=1));h=omega+B
assert omega.min()>1-1e-12 and omega.max()<7+1e-12
fbase=(si/h[:,None]).T.reshape((4,)+shape)
eg=np.zeros((4,4,4,4))
for ids in itertools.permutations(range(4)):eg[ids]=(-1)**sum(ids[i]>ids[j]for i in range(4)for j in range(i+1,4))
pairs=[(sigma,mu,*[i for i in range(4)if i not in (sigma,mu)])for sigma in range(4)for mu in range(4)if sigma!=mu]
nodes,weights=leggauss(nquad);nodes=T*(nodes+1)/2;weights*=T/2
neg=np.ravel_multi_index(((-coords)%N).T,shape)
acc=np.zeros((len(seps),12,V),complex)
arrAxes=(1,2,3,4)
pref1=np.exp(1j*np.pi*(1-seps)/N);pref2=np.exp(-1j*np.pi*(1+seps)/N)
t0=time.time()
for iz,(t,w) in enumerate(zip(nodes,weights)):
 F=np.fft.fftn(fbase*np.exp(-t*omega).reshape(shape)[None,...],axes=arrAxes)
 Fflat=F.reshape(4,V);Fn=Fflat[:,neg].reshape((4,)+shape)
 Fplus=[np.roll(F,-1,axis=mu+1).reshape(4,V)for mu in range(4)]
 for j,r in enumerate(seps):
  Fr=np.roll(Fn,int(r),axis=4)
  Frflat=Fr.reshape(4,V)
  Frminus=[np.roll(Fr,-1,axis=mu+1).reshape(4,V)for mu in range(4)]
  for k,(sig,mu,a,b) in enumerate(pairs):
   X=Fflat[a]*Frminus[mu][b]-Fflat[b]*Frminus[mu][a]
   Y=Fplus[mu][a]*Frflat[b]-Fplus[mu][b]*Frflat[a]
   acc[j,k]+=w*eg[a,mu,b,sig]*(pref1[j]*X+pref2[j]*Y)/(2*V)
 if iz in [0,nquad//4-1,nquad//2-1,3*nquad//4-1,nquad-1]:print("progress",N,iz+1,"/",nquad,"sec",time.time()-t0,flush=True)
b=np.fft.ifftn(acc.reshape((len(seps),12)+shape),axes=(2,3,4,5)).reshape(len(seps),12,V)
del acc
w=1-np.exp(1j*kp);la=np.sum(abs(w)**2,axis=1);mask=la>1e-12
norm=np.zeros(len(seps));maxre=0.;maxtr=0.;maxdirect=0.
for j,r in enumerate(seps):
 bmat=np.zeros((V,4,4),complex)
 for k,(sig,mu,a,beta) in enumerate(pairs):bmat[:,sig,mu]=b[j,k]
 trans=np.einsum('ksm,km->ks',bmat,w)
 norm[j]=192/V*np.sum((np.sum(abs(bmat[mask])**2,axis=(1,2))-np.sum(abs(trans[mask])**2,axis=1)/la[mask])/la[mask])
 maxre=max(maxre,np.max(abs(bmat[neg]-bmat.conj())))
 maxtr=max(maxtr,np.max(abs(trans)))
 # Direct exact closed finite sum on 12 random momenta, plus lowest modes and Nyquist.
 rng=np.random.default_rng(147+N)
 ks=np.vstack((rng.integers(0,N,size=(12,4)),np.eye(4,dtype=int),np.ones((1,4),int)*N//2))
 phase=np.exp(-1j*ap[:,3]*r)/V
 for k0 in ks:
  shift=np.ravel_multi_index(((coords+k0)%N).T,shape);sp=si[shift];sq=si;den=(omega[shift]+omega)*h[shift]*h
  vb=(np.exp(1j*ap)+np.exp(-1j*(ap+2*np.pi*k0/N)))/2
  ir=np.ravel_multi_index(tuple(k0),shape)
  for sig,mu,a,beta in pairs:
   direct=np.sum(phase*eg[a,mu,beta,sig]*(sp[:,a]*sq[:,beta]-sp[:,beta]*sq[:,a])*vb[:,mu]/den)
   maxdirect=max(maxdirect,abs(direct-bmat[ir,sig,mu]))
phase=np.exp(-1j*ap[:,3,None]*seps)/V
P03=-np.mean(si[:,3,None]*np.sin(ap[:,3,None]*seps)/h[:,None],axis=0)
M0=3*P03**2
L=np.mean(np.cos(ap[:,0,None])*np.cos(ap[:,1,None])*si[:,3,None]*np.sin(ap[:,3,None]*seps)/(omega*h*h)[:,None],axis=0)
harm=48*L*L/V;ratio=(norm+harm)/(4*M0)
logerr=(2*nquad+1)*math.log(T)+2*nquad*math.log(14)+4*math.lgamma(nquad+1)-math.log(2*nquad+1)-3*math.lgamma(2*nquad+1)
print("FINAL N",N,"seps",seps,"P03",P03,"M0",M0,flush=True)
print("norm",norm,"harm",harm,"L",L,"total",norm+harm,"ratio beta(1-R)",ratio,"ratio per g²",ratio/4,flush=True)
print("norm*r^6",norm*seps**6,"norm coeff divided log",norm*seps**6/np.log(seps),"harm frac",harm/(norm+harm),flush=True)
print("checks reality",maxre,"transverse",maxtr,"direct sample residual",maxdirect,"Gauss bound",math.exp(logerr) if logerr<700 else float('inf'),"tail",math.exp(-2*T)/2,"sec",time.time()-t0,flush=True)

```

## Propagated analytic quadrature error (not float certification)
For uniform b component error δ from reciprocal quadrature, triangle inequality in transverse covariance weighted norm gives |√C_norm^approx−√C_norm^exact|≤sqrt(192·12/λ_min) δ, λ_min=4 sin²(π/N). At N24 δ≤2(4/sin(π/N))²(2.1242e−18+8.092e−34)≈4e−15; square-root coefficient error ≤7.4e−13, translated normal absolute error ~1e−15 for coefficient of order10^-6. This is conservative exact-node analytic quadrature bound; floating arithmetic not included. Direct sampled b comparison gives empirical float residual ≤few e−16.

## N20 complete, r4/6/8
C_norm [1.5989786589371978e−5,2.6636164723836011e−6,6.8121670772561096e−7], C_h [3.1326067014370401e−8,1.6478576772850386e−8,1.0326318074762949e−8], total βΔ [1.6021112656386347e−5,2.6800950491564513e−6,6.9154302580037390e−7], P03 [−.0027147321834740,−.0006717418117063,−.0002760528779865], β(1−R) [.1811579698374084,.4949532587309822,.7562291281067578]. Harmonic fractions [.19553%,.61485%,1.49323%]. All-mode reality1.41e−18, transverse8.58e−19, direct sampled b1.61e−16; elapsed75s concurrent N24. N16→20 fixed r4 ratio stabilizes0.12%, r6 ~2.9%, r8 ~19.6% due half-period at N16. N24 still pending.

## N24 complete, r4/6/8
C_norm [1.5983845280724094e−5,2.6164161838512152e−6,5.9289055858378995e−7], C_h [1.5584351120245113e−8,8.1601214718559429e−9,4.7716337132326353e−9], total βΔ [1.5999429631844339e−5,2.6245763053230712e−6,5.9766219229702256e−7], P03 [−.0027123675498471,−.0006628475188841,−.0002514469648065], β(1−R) [.1812283659869716,.4977951805603796,.7877379022133288]. Harm fractions [.09741%,.31091%,.79838%]. All-mode reality5.86e−18, transverse1.52e−18, direct sample b1.38e−16; elapsed156s. All requested compute sessions complete.

## Scaling comparison, no physical extrapolation
Cnorm*d⁶/log d N16=[.04746033,.07624692,.16801669], N20=[.04724405,.06935847,.08587732], N24=[.04722650,.06812941,.07474252]. Analytic asymptotic coefficient 72/π⁶=.07489162607730138. N24 r8 numerically within0.20% of analytic value; this isolated agreement at r/N=1/3 does NOT validate asymptotic limit because period and lattice corrections remain and r8 finite. Fixed r at N20→24 ratio changes0.039%,.574%,4.17%; N16 half-period effects at r8 especially large. Finite ratio difference slopes β(1−R) per log d over r4→6 and r6→8: 16: 0.739902015077351, 0.52595996115052; 20: 0.7739144074756338, 0.9082104670236923; 24: 0.7807498308558739, 1.0078581511246145; theoretical asymptotic slope6/π²=.6079271. No convincing constant slope yet; free denominator P03 retains finite-period correction, e.g. N24 r8 |P03|=.000251447 vs infinite continuum leading 1/(π²·8³)≈.000197893. 
All actual computed data are fixed N β-first explicit Gaussian coefficients, no actual diagonal weak-coupling/continuum or physical Ward-normalized inference.
